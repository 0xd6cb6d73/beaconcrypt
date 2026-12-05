<!-- SPDX-License-Identifier: 0BSD -->

# Overview

Beaconcrypt uses a highly modified version of Signal's PQXDH for key establishment and a symmetric ratchet to derive message keys and nonces. It returns opaque byte strings that an application can carry over its chosen transport. Framework metadata outside those strings, such as a Mythic UUID, is not authenticated by beaconcrypt.

## Assumptions

The Beacon must have authentic pins for the Server's Ed25519 public key, ML-DSA-65 public key and numeric identity-key ID. Security also relies on the cryptographic primitives below, secure randomness and protection of endpoint secrets.

Persistent servers must use an authoritative store that protects secret state against disclosure, modification and rollback, and coordinates concurrent operations. The supported interfaces are snapshot storage through `PersistentServer` and row storage through `RowServer` or `CachedRowServer`. Their [storage contracts](persistence.md) prevent stale or independently copied state from reusing ratchet positions. Snapshot and row digests do not authenticate storage.

## Security properties

The symmetric ratchet protects earlier message keys after they have been erased. There is no post-compromise recovery: disclosure of a current chain exposes its descendants because established sessions introduce no fresh secret material.

The record layer also provides message commitment through a modification of [Chan and Rogaway's CTX construction](https://eprint.iacr.org/2022/1260). Ordinary AEAD can admit the same ciphertext and tag under different keys and contexts. The outer commitment prevents such distinct openings of a complete protected payload, assuming BLAKE2b-512 collision resistance and the fixed encoding below.

## Primitives

| Purpose | Primitive |
| --- | --- |
| Beacon Init field signatures | Ed25519 |
| Server response signature | ML-DSA-65 |
| Classical key agreement | X25519 |
| Post-quantum key encapsulation | ML-KEM-768 |
| Key derivation | HKDF-SHA-512 |
| Authenticated encryption | ChaCha20-Poly1305 (IETF) |
| Transcript and commitment hashing | BLAKE2b-512 |

# Wire encoding

Messages use deterministic CBOR arrays defined in [transport.cddl](../beaconcrypt-parse/schema/transport.cddl). Keys and ciphertexts are byte strings; numeric fields are unsigned 64-bit integers. Decoders reject unknown versions or kinds, extra fields, nonminimal encodings, indefinite values and trailing input.

| Message | CBOR array |
| --- | --- |
| `InitKex` | `[3, 0, identityKey, preKey, oneTimeKey, pqKey]` |
| `KexResponse` | `[3, 1, identityKey, ephemeralKey, kemCipherText, appCipherText, keyId, signature]` |
| `CryptoFrame` | `[1, 2, seq, keyId, cipherText]` |

The inclusive limit is **32 MiB (33,554,432 bytes) per complete encoded message**, including headers, authentication tags and commitments. Oversized sends are rejected before ratchet advancement. Registration accepts only version 3; application frames accept only version 1. Peers must use these encodings without fallback.

# Session establishment

The Beacon sends an `InitKex` containing its public keys. The Server performs key agreement and returns a signed `KexResponse` containing its public values, the Beacon's assigned routing ID and the first protected message. The Beacon verifies the Server's signature, derives the same secret and authenticates that first message before accepting the session.

## InitKex

Each Beacon generates an Ed25519 identity keypair, two X25519 keypairs and an ML-KEM-768 keypair. The public fields are encoded as follows, where `SigEd` is a 64-byte Ed25519 signature under the Beacon's identity key over the following encoded buffer:

| Field | Encoding | Bytes |
| --- | --- | --- |
| `identityKey` | `0x01 \|\| Ed25519 public key` | 33 |
| `preKey` | `SigEd \|\| 0x04 \|\| 0x80 \|\| X25519 public key` | 98 |
| `oneTimeKey` | `SigEd \|\| 0x04 \|\| 0x81 \|\| X25519 public key` | 98 |
| `pqKey` | `SigEd \|\| 0x03 \|\| ML-KEM-768 public key` | 1,249 |

The type and role bytes are covered by the signatures. The Server rejects invalid signatures or markers, including an exchange or duplication of the two signed X25519 fields. Init has no Beacon ML-DSA key or signature. Its four field buffers total 1,478 bytes, and the complete CBOR message is 1,490 bytes.

The Server identifies a registration by the concatenation of the decoded Beacon identity public key and one-time X25519 public key, totaling 64 bytes. Once accepted, that identifier is permanently consumed, even if response construction fails. Replays are rejected. A Beacon emits Init at most once. A candidate response rejected before its ML-DSA-65 signature verifies leaves the Beacon waiting with its keys, so an unauthenticated message injected ahead of the genuine response cannot end the registration. Any failure after the signature verifies permanently aborts that Beacon instance.

## Key agreement

The Server generates an ephemeral X25519 keypair and encapsulates to the Beacon's ML-KEM-768 public key. The Beacon decapsulates the response KEM ciphertext to recover the same 32-byte secret `SS`. Both parties convert their Ed25519 identity keys to X25519 for the identity-based DH operations.

| Shared value | Server computation | Beacon computation |
| --- | --- | --- |
| `DH1` | `DH(server_identity_sk, beacon_prekey_pk)` | `DH(beacon_prekey_sk, server_identity_pk)` |
| `DH2` | `DH(server_ephemeral_sk, beacon_identity_pk)` | `DH(beacon_identity_sk, server_ephemeral_pk)` |
| `DH3` | `DH(server_ephemeral_sk, beacon_prekey_pk)` | `DH(beacon_prekey_sk, server_ephemeral_pk)` |
| `DH4` | `DH(server_ephemeral_sk, beacon_onetime_pk)` | `DH(beacon_onetime_sk, server_ephemeral_pk)` |

The 32-byte root secret is HKDF-SHA-512 over `Padding || DH1 || DH2 || DH3 || DH4 || SS`, with no salt and the exact 46-byte `info` value `BeaconcryptPqxdh_CURVE25519_SHA-512_ML-KEM-768`. `Padding` is 32 bytes of `0xFF`. The DH outputs and root secret are erased after use; the Server discards its ephemeral keypair, and the Beacon discards its one-time and ML-KEM keypairs after registration.

## KexResponse

The Server assigns an unused numeric Beacon ID. It returns its 32-byte Ed25519 identity key, 32-byte X25519 ephemeral key, 1,088-byte KEM ciphertext, assigned `keyId`, protected initial message and mandatory 3,309-byte ML-DSA-65 signature.

The initial plaintext is `LE64(keyId) || application_plaintext`. If the application supplies no message, the Server uses a single `0xFF` byte as the application plaintext; an explicitly empty message is rejected. `appCipherText` contains raw `ciphertext || tag || commitment`, with implicit sequence **1** and the pinned numeric **Server** identity-key ID as commitment inputs. It has no nested `CryptoFrame`.

The response signature binds the exact Init fields and Server pins through an Init digest, then authenticates that digest, the response public fields, complete application ciphertext and assigned ID in a versioned, role-separated transcript. The exact signature encoding is defined in [authentication.rs](../beaconcrypt-core/src/authentication.rs).

The Beacon verifies this signature under its pinned ML-DSA-65 key before AD hashing or key agreement; if decoding, the field widths or verification fail, it rejects only that candidate and keeps waiting. It then checks the returned Ed25519 key against its pin before agreement. It then authenticates the initial message using sequence 1 and the pinned Server ID. The recovered plaintext must contain an eight-byte prefix equal to `LE64(keyId)` followed by nonempty application plaintext. Only after these checks does it accept the assigned ID and session, stripping the prefix before returning the application plaintext.

The Server installs the peer only after response encryption, signing and serialization succeed. Application records require an established session. Later application plaintext has no automatic recipient-ID prefix.

## Session associated data

Every protected record in a session, including the initial response, uses the same 151-byte associated data:

```text
A = AD_CONTEXT || BLAKE2b-512(session_transcript)
```

`AD_CONTEXT` is the exact 87-byte UTF-8 string:

```text
BeaconcryptPqxdh_CURVE25519_SHA-512_ML-KEM-768SymRatchet_HKDF_SHA-512_CHACHA20_POLY1305
```

The 2,638-byte session transcript concatenates these fields in order:

| Field | Bytes |
| --- | --- |
| Init `identityKey` | 33 |
| Init signed `preKey` | 98 |
| Init signed `oneTimeKey` | 98 |
| Init signed `pqKey` | 1,249 |
| Response Server identity key | 32 |
| Response ephemeral key | 32 |
| Response KEM ciphertext | 1,088 |
| Assigned Beacon ID as LE64 | 8 |

The Init buffers include all three attached Ed25519 signatures. CBOR framing, response application ciphertext and the response ML-DSA signature are excluded. The Server derives this AD before encrypting the initial message, and the Beacon derives it after verifying the response signature. The session transcript separates registrations even when the identity keys are reused, subject to hash noncollision.

# Message encryption

Each session has independent send and receive chains. A `CryptoFrame` carries the consumed key's sequence in `seq`, the sender's numeric ID in `keyId` and the protected payload in `cipherText`. These metadata remain visible.

## Commitment

For AEAD key `K`, nonce `N`, associated data `A`, ciphertext `CT` and AEAD tag `T`, the protected payload is:

```text
T* = BLAKE2b-512(K || N || A || T || LE64(seq) || LE64(keyId))
protected_payload = CT || T || T*
```

The commitment input has exactly 227 bytes:

| Field | Bytes |
| --- | --- |
| Key `K` | 32 |
| Nonce `N` | 12 |
| Session associated data `A` | 151 |
| AEAD tag `T` | 16 |
| Sequence as LE64 | 8 |
| Sender ID as LE64 | 8 |

All fields have fixed widths, so their concatenation is unambiguous. Sequence and sender ID are bound here rather than appended to the base AEAD associated data. Beaconcrypt retains the original 16-byte AEAD tag for the AEAD open operation and appends the 64-byte outer commitment.

Commitment applies to the complete protected payload. The [commitment reference](ctx-commitment.md) gives the security argument and assumptions; the [multi-opening fixture](multi-opening-fixture.md) demonstrates a real base-AEAD ciphertext with two valid openings that the outer commitments distinguish.

## Ratchet initialization

Both directional chains are derived from the 32-byte root secret using HKDF-SHA-512 with no salt, 64 bytes of output and the exact 45-byte `info` value `SymRatchetInit_HKDF_SHA-512_CHACHA20_POLY1305`:

```text
RM = HKDF(root_secret, info, 64)
Beacon: receive_chain = RM[0:32],  send_chain = RM[32:64]
Server: receive_chain = RM[32:64], send_chain = RM[0:32]
```

Slices use an exclusive upper bound.

## Ratcheting

Each message step uses HKDF-SHA-512 with no salt, 76 bytes of output and the exact 48-byte `info` value `SymRatchetMessage_HKDF_SHA-512_CHACHA20_POLY1305`:

```text
O = HKDF(current_chain, info, 76)
message_key = O[0:32]
next_chain  = O[32:64]
nonce       = O[64:76]
```

The distinct initialization and message labels separate the two KDF uses. The literal in `AD_CONTEXT` is independent of these labels.

A send consumes its message key and advances the chain, including when a later encryption or output step fails. Rejection before key allocation leaves it unchanged. Message keys are erased after use.

## Receiving a CryptoFrame

The protected payload must contain a nonempty ciphertext core, the 16-byte AEAD tag and the 64-byte commitment. The receiver selects the session using `keyId` and obtains the key and nonce for `seq` from its receive chain or skipped-key cache. Sequence zero and previously consumed sequences are rejected.

Let `skipped = seq - current_receive_sequence - 1`. A future sequence is rejected if more than 50 keys would be skipped. The skipped-key cache holds at most 50 keys: if the existing cache plus the newly skipped keys would exceed 50, the receive evicts exactly the excess, lowest sequences first.

The target key is consumed on success and does not occupy a cache slot. A successful future receive advances the chain, applies any eviction and retains skipped keys for out-of-order delivery. A successful cached receive removes only that cached key. Evicted keys are erased, and their frames are afterwards rejected like replays. Only an authenticated frame can trigger eviction, so unauthenticated traffic cannot discard cached keys.

The receiver checks the outer commitment with a constant-time comparison before attempting AEAD decryption. A successful receive consumes the selected key, so replay fails. A rejected frame leaves the receive chain, counter and cache unchanged.

An invalid future frame can still cause up to 51 KDF steps on every retry. Deployments can use per-peer rate limits, admission quotas or transport replay filtering to bound this work.

## Peer retirement

The server can retire an established peer. Retirement is server-local and changes nothing on the wire: the peer's ratchet is erased, its frames are rejected like frames from an unknown `keyId`, and sends to it fail. Its registration identifier stays in the consumed set, so its Init cannot be replayed, and peer key IDs only increase, so a retired ID is never assigned again. The retired beacon is not notified.

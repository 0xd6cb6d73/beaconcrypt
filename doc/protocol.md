<!-- SPDX-License-Identifier: 0BSD -->

# Overview
The protocol uses Signal's `PQXDH` for key establishment alongside a symmetric ratchet that derives message keys and nonces for an AEAD scheme implemented by the RustCrypto backend. The supported high-level runtime stores operational ratchets only for sessions that completed PQXDH establishment or were activated from a fresh snapshot supplied by a trusted persistent store. Within one accepted affine state lineage, each committed send advances the ratchet before another send can use it; the resulting key/nonce-no-reuse claim remains conditional on noncollision of the relevant HKDF output projections and correct use of the persistence contract described below. The interface provides opaque byte strings that either party can put on the wire. The intent is to provide a generic cryptographic layer upon which a transport can be built. Any framework metadata prepended outside beaconcrypt, such as a Mythic UUID, is not protected by this protocol.

## Assumptions
It is assumed that the Server's Ed25519 public key, ML-DSA-65 public key and numeric identity-key ID are pinned in the Beacon and are authentic. Real-world key and nonce uniqueness additionally assumes correct HKDF-SHA-512 execution and noncollision of the relevant derived key/nonce projections. A server that persists or replicates state must use `PersistentServer` with a linearizable, durable, rollback-resistant `SnapshotStore` trusted for integrity and provenance. Snapshot bytes are plaintext and carry no authentication tag, while the unkeyed snapshot digest is an identity and lineage-linking value rather than proof of origin. The composition ledger states the current cryptographic and execution contracts; the primitive choices below do not discharge them.

## Motivation for dropping certain properties
Forward secrecy concerns confidentiality of earlier messages after a later compromise, subject to erasure and the specified reveal interface. Post-compromise security concerns recovery after compromise when fresh secret material enters the protocol. Beaconcrypt uses a symmetric ratchet and has no such recovery: disclosure of a current chain exposes its descendants. Retained skipped keys, old snapshots, copied secrets and application plaintext can also expose earlier messages, so a later compromise does not imply blanket confidentiality of everything previously sent. The choice of a symmetric ratchet reduces protocol and state-management complexity; the checked past-message results and their precise compromise boundaries are described in the verification analysis.

Additionally, the signal protocol also provides something called `message commitment`.
Authenticated encryption with associated data (AEAD) has the property that two plaintexts encrypted under two different keys can generate the same ciphertext and authentication tag.
This may allow an attacker to exploit a confused deputy to get one principal to obtain a different message than other participants.
This attack is often called `invisible salamanders`.
Conditional on BLAKE2b-512 collision resistance and exact production use of the fixed-width transcript, beaconcrypt's complete protected payload provides strong commitment to the key, nonce, associated data, sender ID, encryption-key sequence number, and accepted plaintext through a modification of [Chan and Rogaway's `CTX` scheme](https://eprint.iacr.org/2022/1260).
Lean machine-checks the fixed-width extracted collision witness, and Lean reduces the probability of the corresponding double-opening event in the ideal PQXDH record model losslessly to BLAKE2b collision-resistance advantage; a supplementary ProVerif differential control permits a multi-opening base AEAD and makes the same double-open query unreachable with CTX and reachable without CTX.
Beaconcrypt still transmits the original AEAD tag alongside the outer tag so that it can use the public libsodium interface; the [commitment proof and computational lifting](ctx-commitment.md) explain why retaining that tag does not weaken binding and state the claim's limits.

The deterministic ChaCha20-Poly1305 multi-opening fixture used to test this property, including its Poly1305 derivation and independent verification procedure, is documented in [multi-opening-fixture.md](multi-opening-fixture.md).

## Primitives
| Purpose | Primitive | Bit strength | Rationale |
|--|--|--|--|
| Beacon field signatures | Ed25519 | 128 | Authenticates the three attached Init public-key fields |
| Server response signature | ML-DSA-65 | NIST category 3 | Mandatory response authentication under the pinned Server key |
| Classical KEM | X25519 | 128 | Widely adopted internet standard, small size and high performance |
| PQ KEM| ML-KEM-768 | 192| NIST standard, standardized in TLS as part of xwing (ML-KEM + X25519) |
| Key derivation | HKDF-SHA512 | N/A | PQXDH specifies the use of HKDF |
| Authenticated encryption | ChaCha20-Poly1305 (IETF) | 256 | Used in the TLS 1.3 standard |

# Session establishment
This is the entry point to beaconcrypt and it is initiated by the beacon. The beacon generates a Ed25519 keypair, called the identity key, which will serve as its cryptographic identity for the entire duration of beaconcrypt. The beacon then crafts a `phase1` bundle containing all the public keys necessary for a `PQXDH` protocol run. This bundle contains a ML-KEM public key, and so is rather large. This is analogous to the step where Bob uploads their public parameters to the server in the signal protocol documentation, with the following modifications:
- There are no random `Z` values as XEdDSA is not used, so we convert Ed25519 keys to X25519 format for the DH steps
- There are no explicit key identifiers, as beaconcrypt treats public keys are identifiers 
- There is only a single one-time key, as the beacon can only ever communicate with one remote party
- Init uses attached Ed25519 signatures in the form `signature || buffer`

The server uses these values to perform its leg of the `PQXDH` protocol and initializes its KDF chains using the shared secret. It uses its send chain to derive an encryption key for the initial message, then ratchets. It then sends the relevant public values and the newly-obtained cipher text in the `phase2` bundle.

The beacon receives the initial message and uses the `phase2` bundle to perform the final leg of the `PQXDH` protocol run. It uses the shared secret to initialize its KDF chains, then attempts to decrypt the bundled ciphertext using its receive chain. The session is established only if decryption succeeds, the implicit sequence is 1, the commitment uses the pinned Server ID, and the first eight plaintext bytes equal the outer response’s claimed `keyId` in little-endian form followed by nonempty application plaintext. A response encrypted under another sequence or sender context fails authentication. Established sessions retain the general receive path and its out-of-order delivery rules. At runtime the beacon's operational ratchet is owned only by `BeaconState::Established`, and the server peer map contains only `EstablishedRemote` entries produced by a successful registration commit or fresh restoration through the trusted store. Fresh, pending, and aborted beacon states cannot encrypt or decrypt application records, and the production API does not expose manual peer insertion, ratchet reset, or mutable ratchet access.

The initial sequence check rejects substitution of a later authenticated application record, including a record whose first eight bytes match a relabelled outer `keyId`. The Server generates its registration response at sequence 1; its authenticated binding prefix is checked before the Beacon publishes the assigned ID and ratchet. The [sequence-one change record](https://github.com/0xd6cb6d73/beaconcrypt/blob/e9f5048b8e27144ef3648aa06b09bd063baa38d7/doc/impl/beacon-initial-sequence-one.md) preserves the historical negative-control scenario.

# Message encryption
Established-session encryption wraps its payload in a CBOR message called a `CryptoFrame`, whose metadata supports out-of-order delivery. An established sender derives a key, next chain, and nonce from its current send chain, advances its operational ratchet, and consumes the message key even if encryption fails. The operational ratchet and its secret-bearing chain/material components are not `Clone`, and update APIs return an inert serialized `RatchetSnapshot` rather than another live manager. These ownership controls prevent safe in-process state forks. Restart and multi-owner safety depend on the trusted-store generation/digest/CAS persistence path; key and nonce uniqueness additionally require correct HKDF execution and noncollision of the derived values. Send material is removed logically after the attempt and core arrays use best-effort zeroization on drop, but physical erasure cannot be guaranteed. Receive material is retained only for bounded out-of-order delivery after a successful future receive; every normally rejected receive preserves the complete entry state, while successful authentication consumes the selected record and later replay fails. The commitment described below binds `seq` and `keyId` to the protected payload, with `seq` selecting the derivation position and `keyId` identifying the sender and selected receive ratchet.

## State ownership and persistence

The ordinary `Server` API is an affine, volatile in-memory owner: it is not clonable and exposes neither full-state restoration nor mutable operational ratchets. Deployments that must persist, restart, fail over, or coordinate workers use `PersistentServer`. Its plaintext `ServerSnapshot` envelope carries a lineage, generation, parent digest, version, kind, and canonical server-state payload, but no authentication tag or encryption. `PersistentServer::restore` validates and decodes the current snapshot loaded from the trusted store, verifies canonical re-encoding, and advances the generation by compare-and-swap before making the restored server operational. Every state-changing wrapper withholds its result until the successor snapshot is durably committed; a failed CAS poisons that local owner so it cannot continue as a fork. The `SnapshotStore` implementation is part of the security boundary and is trusted for snapshot integrity and provenance; it must atomically compare the complete trusted head, durably store the replacement, return only the authoritative current snapshot, and keep its state in a rollback-resistant domain. The unkeyed digest links complete records but does not authenticate bytes obtained elsewhere, and neither Lean nor ProVerif proves the external store, digest implementation, crash durability, or deployment discipline. See [State persistence](persistence.md) for the complete contract.

## Commitment
Beaconcrypt uses a commitment scheme based on [`CTX` by Chan and Rogaway](https://eprint.iacr.org/2022/1260).
It is intended to prevent key substitution and bind metadata against substitution; it does not hide the sequence or sender ID that remain visible on the wire.
Because this additional metadata is included in the `CTX` transcript, the encoding must prevent canonicalization ambiguity.
It is therefore critical that every element in the transcript have a fixed size for the reference `beaconcrypt` implementation:
```
-----------------------------------------------------
| ChaCha20-Poly1305 IETF Key (K) - 32 bytes         |
-----------------------------------------------------
| ChaCha20-Poly1305 IETF Nonce (N) - 12 bytes       |
-----------------------------------------------------
| Beaconcrypt PQXDH associated data (A) - 151 bytes |
-----------------------------------------------------
| ChaCha20-Poly1305 IETF Tag (T) - 16 bytes         |
-----------------------------------------------------
| Seq for K as little-endian (S) - 8 bytes          |
-----------------------------------------------------
| Principal ID as little-endian (I) - 8 bytes       |
-----------------------------------------------------
```

The commitment itself, which is 64 bytes, is then computed using the following, where `H` is the unkeyed BLAKE2b hash function with 512 bits of output:
```
H(K, N, A, T, S, I)
```

A canonicalization scheme would have to be used to encode the various elements being included within the `CTX` transcript if the fixed-size assumption were to become false.

The commitment claim applies to the complete protected payload `CT || T || T*`, not to `T*` in isolation.
The Lean extracted-code theorem `ctx_distinct_openings_imply_hash_collision` fixes the same `CT` and `T*` for both openings, lets each opening supply its own tag `T` (one received production payload also fixes `T`), and machine-checks that any semantic difference in key, nonce, associated data, sequence, sender ID, or accepted plaintext produces an explicit collision witness for the supplied pure hash function.
Lean machine-checks the corresponding factor-one ideal-model probability reduction to BLAKE2b-512 collision advantage, while PPT/runtime preservation and the extracted-transcript/adapter bridge are not mechanized.
Lean/VCVio proves modified-CTX integrity and privacy bounds using the stated nonce-AEAD endpoints and a classical random oracle, with explicit secret-prefix guessing and query-accounting terms. A classical random oracle is an additional idealization, not a consequence of BLAKE2b collision resistance. Component games, their composition in the classical deployment experiment, and the remaining native/mandatory-ML boundary have distinct scopes described in the verification analysis.
The ProVerif negative control independently demonstrates the ideal-hash CTX benefit with a deliberately multi-opening base AEAD; it is supplementary symbolic evidence rather than a proof of BLAKE2b.
The exact game, proof connection, advantage bound, and assumptions are given in [ctx-commitment.md](ctx-commitment.md), and the [concrete negative-control fixture](multi-opening-fixture.md) supplies one real `CT || T` value with two distinct valid base-AEAD openings.

The classical common deployment experiment composes the authenticated root, initial and evolving chains, and record layer under its stated primitive games, functional/codec contracts, budgets, random-oracle idealizations, and reveal profile. Historical identity-based deployment instantiations retain their own explicit scope. Generic current post-hash suffixes may accept a public AD151 parameter, while the actual Native/World path derives a separate value for each session through the transcript-hash continuation; a fixed public parameter alone does not establish that whole-source correspondence or a complete global security lift. The composition ledger states the present assumptions and exclusions, including the different Extract-family premise of separate designated-target theorems.

## Ratchet initialization
Beaconcrypt uses a symmetric ratchet protocol for CKA. This provides forward, but not post-compromise, secrecy. There are two ratchets, one for encrypting messages to be sent (`send`), and one for decrypting received messages (`recv`). Both ratchets are initialized from a single 256 bit secret value derived from the `PQXDH` protocol run. Because of the `send`/`recv` division, the server and beacon have a slightly different initialization routine:
```
RM = KDF(DS, info)
LHS = RM[0..31]
RHS = RM[32..63]

// beacon side
RK = LHS
SK = RHS
// server side
RK = RHS
SK = LHS
```
Where:
 - `KDF` is HKDF-SHA-512(IKM, INFO) with no salt and 64 bytes of output
 - `DS` is the `PQXDH` derived secret
 - `info` is the 45-byte `SymRatchetInit_HKDF_SHA-512_CHACHA20_POLY1305` string as UTF-8 bytes
 - `RK` is the initial state of the `recv` key chain
 - `SK` is the initial state of the `send` key chain

## Ratcheting
The `send` and `recv` key chain are ratcheted foward on every encryption and decryption operation, respectively. The ratchet output is used to generate three things: the new state of the key chain, the message key, and the message nonce:
```
O = KDF(KCS, info)
K = O[..31]
S = [32..63]
N = [64..75]
```
Where:
 - `KDF` is HKDF-SHA-512(IKM, INFO) with no salt and 76 bytes of output
 - `KCS` is current state of the chain being ratcheted
 - `info` is the 48-byte `SymRatchetMessage_HKDF_SHA-512_CHACHA20_POLY1305` string as UTF-8 bytes
 - `K` is the message key
 - `S` is the new state of the ratchet
 - `N` is the message nonce

Initial and message-step expansions use different literal HKDF `info` strings even when their 32-byte inputs are equal. The 64-byte initial expansion is therefore not obtained by truncating the 76-byte message-step stream. Output length alone is not domain separation; the distinct labels supply it. The older 41-byte symmetric-ratchet string remains only in AD_CONTEXT.

# Protocol message

## Wire encoding

Messages use exact deterministic CBOR arrays from [transport.cddl](../beaconcrypt-parse/schema/transport.cddl); keys and ciphertexts are byte strings, and numeric fields are unsigned 64-bit integers. Decoders require complete input and reject unknown versions/kinds, extra fields, nonminimal encodings, and indefinite values.

| Message | CBOR array |
| --- | --- |
| `InitKex` | `[3, 0, identityKey, preKey, oneTimeKey, pqKey]` |
| `KexResponse` | `[3, 1, identityKey, ephemeralKey, kemCipherText, appCipherText, keyId, signature]` |
| `CryptoFrame` | `[1, 2, seq, keyId, cipherText]` |

The inclusive limit is **32 MiB (33,554,432 bytes) per complete encoded message**, including every header, authentication tag, and commitment. Exact size checks reject oversized sends before output allocation or ratchet advancement; they do not cap plaintext snapshots or JSON state. This replaces the former Cap'n Proto wire format without fallback; peers and queued messages must use CBOR. Registration versions 1 and 2 are rejected without fallback; data frames retain version 1. Snapshot version 4 and row version 2 are independently incompatible with their predecessors. The commitment still uses fixed-width LE64 sequence and sender inputs.

## CryptoFrame
This is the most basic framing for an encrypted message within beaconcrypt. It is defined in [transport.cddl](../beaconcrypt-parse/schema/transport.cddl). It carries a key identifier (`seq`), a key identifier `keyId`, and the encrypted data under `cipherText`. These messages are closely tied to the ratcheting mechanism. To create such a message, the writer must:
- Reject a complete encoded frame above the message limit before ratcheting
- Ratchet their `send` keychain forward and get the sequence number `key_seq`
- Use their current `send` key to encrypt the message into a pair of temporary variables `CT` and `T` 
- Compute the commitment `T*` using `Hash(Key, Nonce, Associated Data, T, key_seq, key_id)`
  - The hash function is unkeyed Blake2b with a 512bit output length
  - `key_seq` and `key_id` are serialized as little-endian 64-bit unsigned integers
  - `key_id` is the principal's public key identifier
- Append `T` and `T*` to `CT` and place the resulting buffer in `cipherText`
- Set `seq` to `key_seq`
- Set `keyId` to `key_id`
- Delete the current `send` key

To read a `CryptoFrame`, the reader must:
- Reject an empty, oversized, unparsable, or too-short frame before changing ratchet state
- Use `keyId` to select the sender's identity, associated data, and receive ratchet
- Reject sequence zero and any old sequence whose cached key has already been consumed
- Check that a future `seq` is admissible under the receive gap
  - Let `skipped = seq - current_receive_sequence - 1`; the target itself is consumed separately
  - The reference implementation permits at most 50 skipped keys, allowing up to 51 derivations including the target
  - Abort processing without changing state if the gap is exceeded
  - The receive cache holds at most 50 keys. If the cached keys plus `skipped` would exceed 50, plan to evict exactly the excess, lowest sequences first
- Privately prepare the candidate receive transition without changing the live receive chain, counter, or cache
  - For a future `seq`, derive the bounded candidate chain and material while staging only the skipped keys and the planned eviction; keep the target material separate
  - For an old `seq`, select the exact sequence-tagged cached key without removing or moving it
- Extract `CT`, `T` and `T*` from the `cipherText` field
- Compute the commitment `T*'` using `Hash(Key, Nonce, Associated Data, T, seq, keyId)`
  - The hash function is unkeyed Blake2b with a 512bit output length
  - `seq` and `keyId` are serialized as little-endian 64-bit unsigned integers
- Perform a constant-time comparison of `T*` and `T*'`
  - Reject the frame with the complete entry state unchanged if there is a mismatch
- Use the privately selected key associated with `seq` to decrypt
  - Reject the frame with the complete entry state unchanged if AEAD authentication fails
- Publish the prepared receive chain, counter, eviction, and skipped keys only after successful authentication, and consume rather than cache the target key
  - Evicted keys are erased; their frames are afterwards rejected like replays. Only an authenticated frame can trigger eviction, so unauthenticated traffic cannot discard cached keys

State-neutral rejection prevents unauthenticated traffic from consuming receive-cache capacity, but it trades that protection for bounded recomputation: retrying the same invalid future frame can repeat up to 51 private ratchet-KDF steps—50 skipped-key derivations plus the separately consumed target. Deployments should apply per-peer rate limits, admission quotas, or transport replay filtering as external availability controls; those controls must not encode rejection by mutating the cryptographic ratchet.

## Peer retirement
The server can retire an established peer. Retirement is server-local and changes nothing on the wire: the peer's ratchet is erased, its frames are rejected like frames from an unknown `keyId`, and sends to it fail. Its registration identifier stays in the consumed set, so its Init cannot be replayed, and peer key IDs only increase, so a retired ID is never assigned again. The retired beacon is not notified.

## InitKex
This message starts the beacon registration process by initiating the `PQXDH` protocol run. It is defined in [transport.cddl](../beaconcrypt-parse/schema/transport.cddl). It must only be run once per beacon instance. The Beacon constructor and Init controller generate the required Ed25519, X25519 and ML-KEM-768 key material through the configured crypto backend before constructing this message. Ed25519 and ML-KEM-768 public keys are encoded as a one-byte type marker followed by the public-key buffer. The two X25519 fields additionally authenticate their semantic role and are encoded as `[type: u8, role: u8, key]`: `preKey` is `[0x04, 0x80, 32-byte key]` and `oneTimeKey` is `[0x04, 0x81, 32-byte key]`. Type markers occupy the low half of the byte domain and role markers the high half, so the domains are disjoint. The beacon builds this message as follows:
- Set `identityKey` to the beacon's Ed25519 encoded identity public key
- Set `preKey` to the complete type-and-prekey-role encoded X25519 public key signed under the beacon's identity key
- Set `oneTimeKey` to the complete type-and-one-time-role encoded X25519 public key signed under the beacon's identity key
- Set `pqKey` to the beacon's ML-KEM-768 encoded ML-KEM public key signed under the beacon's identity key

The three Init public-key signatures use the attached Ed25519 encoding `signature || buffer`. Init has no Beacon ML-DSA key or signature field. The response has a separate, mandatory 3,309-byte Server ML-DSA-65 signature field. Both roles retain the exact four decoded Init buffers until the response public fields are available; their combined width is 1,478 bytes, and the complete Init CBOR encoding is 1,490 bytes.

The signed X25519 payloads are now 34 bytes and are intentionally incompatible with the former 33-byte encodings that did not distinguish prekeys from one-time keys. A live Beacon emits its registration bundle at most once. A candidate response that is rejected before its ML-DSA-65 signature verifies leaves the Beacon waiting with its keys, so an unauthenticated message injected ahead of the genuine response cannot end the registration; any failure after the signature verifies permanently aborts that Beacon object. No Init field depends on the Beacon's Server pin, so the Server cannot detect a Beacon pinned to a different Server ML-DSA-65 key: it accepts that request, permanently consumes its registration identifier and returns a response, and that Beacon never completes, because the response signature does not verify under its pin and the Init digest bound to that pin.

The server must use this message as follows:
- Verify that all keys except `identityKey` are signed under `identityKey`
- Reject an X25519 field unless both its type marker and its field-specific role marker match; exchanging or duplicating the two valid signed fields is invalid
- Construct the 64-byte registration identifier as the decoded beacon identity public key followed by the decoded signed one-time X25519 public key
- Reject the message if that exact identifier is already in the server's consumed-registration set
- Generate its ephemeral X25519 keypair
- Encapsulate the PQ shared secret (`SS`) using `pqKey`
- Convert the beacon's Ed25519 identity public key and the Server's Ed25519 identity secret key to their X25519 counterparts (thereafter they use the `_kex` suffix)
- Perform the 4 Diffie Hellman rounds
  - dh1 = DH(`server_id_sk_kex`, `beacon_prekey_pk`)
  - dh2 = DH(`ephemeral_sk`, `beacon_id_pk_kex`)
  - dh3 = DH(`ephemeral_sk`, `beacon_prekey_pk`)
  - dh4 = DH(`ephemeral_sk`, `beacon_onetime_pk`)
- Compute the derived secret `KDF(Padding || DH1 || DH2 || DH3 || DH4 || SS)` using the exact 46-byte HKDF `info` string `BeaconcryptPqxdh_CURVE25519_SHA-512_ML-KEM-768`
  - `Padding` is 32 `0xFF` bytes
- Delete all Diffie Hellman output
- Add the registration identifier to the consumed set before returning the pending response material; this is permanent even if response construction later fails
- Return the KEM ciphertext, derived secret, ephemeral public key and beacon public key

## KexResponse
This message enables the beacon to obtain the elements it needs to derive the shared secret. It is defined in [transport.cddl](../beaconcrypt-parse/schema/transport.cddl). It is intrinsically linked to the corresponding `InitKex` which intiated the protocol run. It is expected that the server will create this message immediately after parsing a valid `InitKex`. It also potentially carries the first of the server's messages to the beacon. The server must contruct it as follows:
- Create a new key ID to assign to the beacon using checked increment; abort if the counter is exhausted or the exact next ID is already occupied
- Stage a new known cryptographic identity using the beacon's public key and newly created key ID without publishing it yet
- Set the `keyId` field to the newly generate beacon's key ID
- Set the `ephemeralKey` field to the X25519 ephemeral public key from the corresponding `InitKex`
- Set the `identityKey` to the server's Ed25519 public key
- Set the `kemCipherText` to the KEM ciphertext from the corresponding `InitKex`
- Hash the exact 2,638-byte session transcript described below and form AD151 as the fixed 87-byte context followed by that 64-byte digest
- Initialize the two directional chains from the derived secret using the exact 45-byte HKDF `info` string `SymRatchetInit_HKDF_SHA-512_CHACHA20_POLY1305`; subsequent message steps use the distinct 48-byte label `SymRatchetMessage_HKDF_SHA-512_CHACHA20_POLY1305`
- Delete the derived secret
- Encode the assigned beacon key ID as an eight-byte little-endian value and prepend it to the first message, or to a single `0xFF` byte when no message was supplied
- Set `appCipherText` directly to the encrypted `ciphertext || tag || commitment`, without a nested CBOR frame
- Use implicit sequence `1` and the pinned numeric server identity-key ID as commitment inputs
- Hash the versioned response transcript, which includes the retained Init digest, all response public fields, complete application ciphertext and assigned ID, then sign the role-separated digest with the Server ML-DSA-65 key
- Delete the ephemeral key pair
- After encryption, signing and serialization succeed, atomically commit the key-ID counter, staged peer identity, and ratchets
- Return the serialized registration response and key ID to the caller

Upon reception, the beacon must process this message as follows:
- Verify the mandatory response ML-DSA-65 signature using the pinned Server key and the same versioned response transcript; if decoding, the field widths, or verification fail, reject this candidate before AD hashing or agreement and keep waiting for the response with the pending keys unchanged
- Every later failure aborts registration
- Hash the exact 2,638-byte session transcript described below and form AD151 as the fixed 87-byte context followed by that 64-byte digest
- Check that `identityKey` contains the pinned Server Ed25519 key; abort before agreement in case of mismatch
- Decapsulate the shared PQ secret using `kemCipherText` adn the beacon's KEM secret key
- Convert the Beacon's Ed25519 identity secret key and the Server's Ed25519 identity public key from `identityKey` to their X25519 counterparts (thereafter they use the `_kex` suffix)
- Compute the 4 Diffie Hellman rounds
  - dh1 = DH(`beacon_prekey_sk`, `server_id_pk_kex`)
  - dh2 = DH(`beacon_id_sk_kex`, `server_ephemeral_pk`)
  - dh3 = DH(`beacon_prekey_sk`, `server_ephemeral_pk`)
  - dh4 = DH(`beacon_onetime_sk`, `server_ephemeral_pk`)
- Compute the derived secret `KDF(Padding || DH1 || DH2 || DH3 || DH4 || SS)` using the exact 46-byte HKDF `info` string `BeaconcryptPqxdh_CURVE25519_SHA-512_ML-KEM-768`
  - `Padding` is 32 `0xFF` bytes
- Delete its one-time keypair.
- Delete its PQ keypair
- Delete all Diffie Hellman output
- Treat `keyId` as the proposed assigned identity, without publishing it yet
- Initialize the two directional chains using the exact 45-byte HKDF `info` string `SymRatchetInit_HKDF_SHA-512_CHACHA20_POLY1305`; subsequent message steps use the distinct 48-byte label `SymRatchetMessage_HKDF_SHA-512_CHACHA20_POLY1305`
- Delete the derived secret
- Authenticate and decrypt raw `appCipherText` using the initial `recv` keychain, implicit sequence `1`, and pinned numeric server identity-key ID; otherwise abort registration and discard the staged ratchet
- Split the authenticated plaintext into its eight-byte prefix and remaining application plaintext, and require the prefix to equal the little-endian encoding of `keyId`
- Commit the assigned identity and staged ratchets only after that check passes
- Strip the prefix before returning the application plaintext
- If decryption is successful, return the plaintext to the caller oherwise abort the protocol and delete the previously derived cryptographic state

# Protocol details
The current 151-byte associated data is `AD_CONTEXT || BLAKE2b-512(T)`. `AD_CONTEXT` is exactly the 87-byte concatenation `BeaconcryptPqxdh_CURVE25519_SHA-512_ML-KEM-768SymRatchet_HKDF_SHA-512_CHACHA20_POLY1305`; its retained 41-byte suffix is a context literal, independent of the new 45-byte initialization and 48-byte message-step KDF labels. The 2,638-byte transcript `T` concatenates the exact decoded Init `identityKey` (33), signed `preKey` (98), signed `oneTimeKey` (98), signed `pqKey` (1,249), response Server identity key (32), ephemeral key (32), KEM ciphertext (1,088), and assigned ID as LE64 (8), in that order. It includes all three attached Ed25519 signatures and excludes CBOR framing, response application ciphertext and the response ML-DSA signature. The Server derives it before sealing the first protected record; the Beacon derives it after verifying the response signature and before opening that record. Both retain the digest in the completed session binding and reuse the same AD for that session's records. Subject to session-hash noncollision, different registrations are separated by their complete session transcript rather than just the identity pair.

Authenticated Init fields encode an Ed25519 public key as `0x01 || pk`, an ML-KEM-768 public key as `0x03 || pk`, an X25519 prekey as `0x04 || 0x80 || pk`, and an X25519 one-time key as `0x04 || 0x81 || pk`, so algorithm and X25519 role encodings are disjoint. All encrypted `CryptoFrame`s carry a sequence number `seq` and sender identity `keyId`. Those two per-record fields are not appended to the base AEAD AD; the unlabeled CTX commitment binds them as separate LE64 values after the retained AEAD tag. The current CTX input is 227 bytes, with field boundaries at 0, 32, 44, 195, 211, 219 and 227.

The `KexResponse.keyId` field claims the receiving beacon’s assigned routing ID; the response payload has no inner frame, and authenticates implicit sequence `1` plus the pinned numeric server ID. The Server prepends the assigned ID to its initial registration plaintext. Later application plaintext has no automatic recipient prefix. This does not change the 151-byte session associated data or CTX commitment layout used for subsequent records.

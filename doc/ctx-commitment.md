<!-- SPDX-License-Identifier: 0BSD -->

# CTX commitment

ChaCha20-Poly1305 can admit different keys and contexts that open the same ciphertext and tag to different plaintexts. Beaconcrypt adds an outer commitment to prevent that ambiguity and to bind each protected payload to its sequence number and sender ID.

## Construction

For a ChaCha20-Poly1305-IETF key `K`, nonce `N`, associated data `A`, plaintext `M`, sequence `S`, and sender key identifier `I`, let `(C, T) = AEAD.Seal(K, N, A, M)`. Here `C` is the ciphertext core and `T` is the 16-byte Poly1305 tag. Beaconcrypt computes the 64-byte outer commitment `U` and protected payload `R` as follows:

```text
X = K || N || A || T || LE64(S) || LE64(I)
U = BLAKE2b-512(X)
R = C || T || U
```

The transcript `X` is exactly 227 bytes:

| Field | Size |
| --- | --- |
| Key `K` | 32 bytes |
| Nonce `N` | 12 bytes |
| Associated data `A` | 151 bytes |
| AEAD tag `T` | 16 bytes |
| Little-endian sequence `S` | 8 bytes |
| Little-endian sender ID `I` | 8 bytes |

The associated data is the fixed 87-byte protocol context followed by a 64-byte BLAKE2b session transcript hash. That hash binds all four exact Init fields, including the three attached Ed25519 signatures, and the response Server identity key, ephemeral key, KEM ciphertext and assigned ID. Both participants use the same associated data throughout the session. The complete encoding is specified in [protocol.md](protocol.md#session-associated-data).

This modifies Chan and Rogaway's [CTX transform](https://eprint.iacr.org/2022/1260.pdf): beaconcrypt adds `S` and `I` to the hash input and retains the base tag `T` for the AEAD open interface. Retaining `T` does not weaken binding because one protected payload fixes that tag for both candidate openings.

## What is committed

An explanation of a protected payload `R = C || T || U` is a tuple `(K, N, A, S, I, M)` for which both verification checks succeed:

```text
U == BLAKE2b-512(K || N || A || T || LE64(S) || LE64(I))
AEAD.Open(K, N, A, C || T) == M
```

The commitment claim says that finding one payload with two distinct successful explanations requires finding a BLAKE2b-512 collision. Distinct explanations may differ in key, nonce, associated data, sequence, sender ID or accepted plaintext. This holds even when the adversary chooses or knows both keys.

The complete payload `R` is the committing ciphertext. The outer value `U` does not hash `C`, so its value alone does not commit to the plaintext. Authentication of a modified ciphertext core still relies on the base AEAD. Sequence numbers and sender IDs remain visible on the wire.

## Why binding holds

Suppose two distinct explanations are accepted for the same `C || T || U`, and let their hash inputs be `X` and `X'`. Both outer checks succeed, so:

```text
BLAKE2b-512(X) = U = BLAKE2b-512(X')
```

If `X = X'`, the fixed field widths and full-width LE64 encodings imply equality of `K`, `N`, `A`, `T`, `S` and `I`. Deterministic AEAD opening of the same `C || T` under the same key, nonce and associated data then gives the same plaintext. That contradicts the explanations being distinct. Therefore `X != X'`, giving a hash collision.

Lean checks this collision witness for the [extracted fixed-width transcript](../beaconcrypt-core/proofs/lean/BeaconcryptCore/Refinement/CommitmentSurface.lean). The [ideal-model reduction](../beaconcrypt-core/proofs/lean/BeaconcryptCore/Computational/CtxReduction.lean) also checks the probability bound:

```text
Pr[two distinct accepted explanations]
  ≤ Adv_BLAKE2b-collision
```

The reduction has factor one and needs no additional AEAD-security term. The same bound covers an adversary choosing two encryption inputs that produce the same protected payload; allowing an arbitrary shared payload is the stronger game.

Under the additional ideal-random-function heuristic, `Q` distinct transcript evaluations collide with probability at most `Q(Q - 1) / 2^513`, giving generic classical birthday work on the order of `2^256`. This is a heuristic estimate, not a concrete security proof of BLAKE2b.

## Integrity and confidentiality

Binding alone does not establish integrity or confidentiality. In particular, collision resistance alone does not justify publishing a digest that contains the secret key as ordinary input. The following results additionally model the hash as a classical random oracle shared by honest commitments, adversarial queries and verification.

Both games use one uniformly sampled hidden 32-byte key and permit adaptive hash and encryption queries. Encryption rejects repeated 12-byte nonces. Let `qH` bound public hash queries and `qE` bound encryption queries.

### Integrity

The adversary wins by submitting an accepted nonce, context and protected payload whose complete tuple was not returned by an earlier encryption query. The context includes associated data, sequence and sender ID, so reusing a base ciphertext under changed metadata is also covered. The verifier uses the actual AEAD opening; the adversary need not predict the plaintext.

For `qE < 2^96`, the [checked integrity bound](../beaconcrypt-core/proofs/lean/BeaconcryptCore/Computational/CtxUnclaimedAcceptance.lean) is:

```text
Pr[fresh accepted forgery]
  ≤ Adv_INT-CTXT + Adv_IND$-validation + qH / 2^128 + 2^-512
```

The first term bounds a fresh base-AEAD forgery. The remaining terms cover an earlier base output accepted under changed metadata: either an adversarial hash query contains the hidden key prefix or a fresh 512-bit commitment is guessed. `Adv_IND$-validation` is the distinguishing advantage of the reduction that validates candidate keys using an extra encryption. A separate key-probe formulation replaces that term and `qH / 2^128` with `Adv_IND$-probe + qH / 2^256`.

### Confidentiality

The real game returns `C || T || U`. The ideal game returns an independent random body of the same length, a random 16-byte base tag and a random 64-byte commitment, while preserving public hash consistency and nonce-reuse rejection.

For `qE < 2^96`, the [checked confidentiality bound](../beaconcrypt-core/proofs/lean/BeaconcryptCore/Computational/CtxComputationalPrivacy.lean) is:

```text
Adv_CTX-privacy
  ≤ Adv_IND$-view + Adv_IND$-validation + qH / 2^128
```

The view reduction compares base-AEAD ciphertexts with random output; the distinct validation reduction bounds queries containing the hidden key prefix. The key-probe alternative replaces the validation term and `qH / 2^128` with `Adv_IND$-probe + qH / 2^256`. No ciphertext-integrity or commitment-guessing term is needed for this confidentiality bound.

These advantage terms refer to the modeled nonce-AEAD reductions, not numerical estimates for ChaCha20-Poly1305. The prefix-query cost is charged once in each bound.

## Independent checks

The [multi-opening fixture](multi-opening-fixture.md) constructs one real ChaCha20-Poly1305 ciphertext and tag with two valid openings to distinct plaintexts. Both base openings succeed, while their outer commitments differ.

A supplementary [ProVerif negative control](../beaconcrypt-core/proofs/pro-verif/aead-commitment-negative-control.pvl) likewise permits multiple base-AEAD openings. Its double-opening query is unreachable [with CTX](../beaconcrypt-core/proofs/pro-verif/aead-commitment.pv) and reachable [without CTX](../beaconcrypt-core/proofs/pro-verif/aead-no-commitment.pv). This is symbolic evidence of the transform's benefit.

## Assumptions and scope

| Result | Assumptions and scope |
| --- | --- |
| Binding | Exact 227-byte encoding, deterministic opening and BLAKE2b-512 collision resistance. The checked reduction does not establish a concrete collision bound for BLAKE2b. |
| One-key integrity and confidentiality | A uniform hidden key, nonce-respecting encryption, bounded queries, the stated nonce-AEAD security games and a shared classical random oracle. These are classical results, not quantum-random-oracle results. |
| Protocol use | The intended associated data, sequence and sender ID must reach the record layer and remain associated with the correct principal. Independent-key results cannot simply be applied to correlated ratchet keys. |
| Implementation | Native primitive correctness, source translation and Rust/compiler behavior remain part of the trusted boundary. These component results do not establish physical erasure, whole-protocol side-channel resistance or post-compromise recovery. |

The outer commitment does not establish sender identity by itself: anyone knowing a key and its context can compute it. It binds parsed fields, not a unique transport serialization or the external meaning assigned to a numeric ID by an application.

The [computational security analysis](../beaconcrypt-core/proofs/computational-security-proof.md) describes how record results compose with registration and the key schedule, including the current mandatory Server ML-DSA authentication and transcript-derived AD151 runtime. It distinguishes that runtime from historical identity-based profiles and states their primitive, codec, storage and execution contracts. The [trust-boundary record](../beaconcrypt-core/proofs/trusted-boundary.md) gives the implementation evidence. The commitment games here do not assert the CTX paper's complete adaptive CAE formulation.

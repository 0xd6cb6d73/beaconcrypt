import BeaconcryptCore.Computational.CtxNonceAeadIndDollarValidation
import BeaconcryptCore.Computational.FullOutputValidationProbability
import Mathlib.Data.Vector.Mem

set_option warningAsError true

/-!
# Full-output fresh-nonce validation

This sibling of the tag-only validation reduction encrypts a fixed public 32-byte message and compares the entire raw ciphertext body and detached tag. Candidate encryption outputs need not have the expected body length: wrong-length outputs simply cannot equal a random validation response.
-/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
namespace BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation
open CtxRomAuth CtxIndependentTags CtxNonceAeadIntCtxt CtxNonceAeadIndDollar
open CtxNonceAeadIndDollarValidation

/-- Public validation plaintext; its bytes carry no source secret. -/
def validationPlaintext : Pqxdh.Bytes := List.replicate 32 0

/-- The existing single fresh validation seal, with a 32-byte message and public empty AD. -/
def validationInput (nonce : CtxNonce) : ModifiedNonceAeadSealInput :=
  ⟨nonce, [], validationPlaintext⟩

@[simp] theorem validationInput_nonce (nonce : CtxNonce) : (validationInput nonce).nonce = nonce := rfl

@[simp] theorem validationPlaintext_length : validationPlaintext.length = 32 := rfl

/-- Exact local primitive result, without assuming a body-length law for arbitrary real primitives. -/
def candidateCiphertext (c : Pqxdh.Crypto) (key : CtxKey)
    (nonce : CtxNonce) : ModifiedNonceAeadCiphertext :=
  let sealed := c.aeadSeal key.toList nonce.toList [] validationPlaintext
  ⟨sealed.1, sealed.2, c.aeadSeal_tag_length _ _ _ _⟩

/-- Candidates are fixed by the complete source prefix, before the fresh validation reply. -/
def candidateVector (c : Pqxdh.Crypto) (nonce : CtxNonce)
    {qHash : ℕ} (probes : CtxKeyProbes qHash) :
    List.Vector (Option ModifiedNonceAeadCiphertext) qHash :=
  List.Vector.ofFn fun i => (probes.get i).map fun key => candidateCiphertext c key nonce

/-- Full raw body/tag equality, including rejection of wrong-length local outputs. -/
def CiphertextHit {qHash : ℕ}
    (candidates : List.Vector (Option ModifiedNonceAeadCiphertext) qHash)
    (ciphertext : ModifiedNonceAeadCiphertext) : Prop :=
  ∃ i : Fin qHash, candidates.get i = some ciphertext

/-- Executable full-output comparison over a fixed candidate vector. -/
def candidatesAccept {qHash : ℕ}
    (candidates : List.Vector (Option ModifiedNonceAeadCiphertext) qHash)
    (response : Option ModifiedNonceAeadCiphertext) : Bool :=
  match response with
  | none => false
  | some ciphertext => candidates.toList.any (fun candidate => candidate == some ciphertext)

/-- Executable finite decision, with exactly one local seal per populated candidate slot. -/
def validationAccept (c : Pqxdh.Crypto) (nonce : CtxNonce)
    {qHash : ℕ} (probes : CtxKeyProbes qHash)
    (response : Option ModifiedNonceAeadCiphertext) : Bool :=
  candidatesAccept (candidateVector c nonce probes) response

/-- Distinct ordinary Boolean IND-dollar client; the candidate vector is fixed before its one validation reply. -/
noncomputable def reduction (c : Pqxdh.Crypto) {qHash qSeal : ℕ}
    (adversary : CtxQueryBoundedAdversary qHash qSeal) : ModifiedNonceAeadINDDollarAdversary :=
  ⟨do
    let result ← (simulateQ ctxRetainedBaseReductionImpl adversary.main).run emptyCtxIndependentTagState
    let nonce := chooseFreshCtxNonce result.2.usedNonces
    let probes := ctxPrefixProbeVector qHash result.2.publicInputs
    let response ← queryModifiedNonceAeadSeal (validationInput nonce)
    pure (validationAccept c nonce probes response)⟩

/-- Advantage of the actual full-output construction, distinct from the old tag-only reduction. -/
noncomputable def advantage (c : Pqxdh.Crypto) {qHash qSeal : ℕ}
    (adversary : CtxQueryBoundedAdversary qHash qSeal) : ℝ :=
  modifiedNonceAeadINDDollarAdvantage c (reduction c adversary)

/-- Both independently sampled components of a random validation response. -/
abbrev ValidationSample := FixedBytes 32 × FixedBytes 16

/-- Injective raw rendering of the random body and tag. -/
def sampleCiphertext {bodyBytes : ℕ} (sample : FixedBytes bodyBytes × FixedBytes 16) : ModifiedNonceAeadCiphertext :=
  ⟨sample.1.toList, sample.2.toList, sample.2.toList_length⟩

theorem sampleCiphertext_injective {bodyBytes : ℕ} : Function.Injective (sampleCiphertext (bodyBytes := bodyBytes)) := by
  exact fun _ _ equal => Prod.ext (Subtype.ext (congrArg ModifiedNonceAeadCiphertext.body equal))
    (Subtype.ext (congrArg ModifiedNonceAeadCiphertext.tag equal))

/-- A body with any other length cannot be mistaken for a random validation reply. -/
theorem wrongLength_ne_sample (candidate : ModifiedNonceAeadCiphertext)
    (wrong : candidate.body.length ≠ 32) (sample : ValidationSample) :
    candidate ≠ sampleCiphertext sample :=
  fun equal => wrong ((congrArg (fun ciphertext : ModifiedNonceAeadCiphertext => ciphertext.body.length) equal).trans
    sample.1.toList_length)

/-- A real key occurrence supplies the entire exact ciphertext, even for unusual body lengths. -/
theorem keyProbeHit_implies_ciphertextHit (c : Pqxdh.Crypto) (key : CtxKey) (nonce : CtxNonce)
    {qHash : ℕ} (probes : CtxKeyProbes qHash)
    (hit : CtxKeyProbeHit key probes) :
    CiphertextHit (candidateVector c nonce probes) (candidateCiphertext c key nonce) := by
  obtain ⟨i, selected⟩ := hit
  refine ⟨i, ?_⟩
  simp [candidateVector, selected]

/-- Independent 32-byte body and 16-byte tag have 384 random bits. -/
theorem validationSample_card : Fintype.card ValidationSample = 2 ^ 384 := by
  norm_num [ValidationSample, Fintype.card_prod, card_vector,
    show Fintype.card UInt8 = 256 from rfl]

/-- Full raw comparison has one inverse-384-bit allowance per candidate slot. -/
theorem randomSample_hit_le {qHash : ℕ}
    (candidates : List.Vector (Option ModifiedNonceAeadCiphertext) qHash) :
    Pr{let sample ← $ᵗ ValidationSample}[CiphertextHit candidates (sampleCiphertext sample)] ≤
      (qHash : ℝ≥0∞) * (((2 ^ 384 : ℕ) : ℝ≥0∞))⁻¹ := by
  simpa only [CiphertextHit, validationSample_card] using
    FullOutputValidationProbability.vector_le (sampleCiphertext (bodyBytes := 32)) sampleCiphertext_injective candidates

/-- Exact finite-scan specification. -/
theorem candidatesAccept_iff {qHash : ℕ}
    (candidates : List.Vector (Option ModifiedNonceAeadCiphertext) qHash)
    (ciphertext : ModifiedNonceAeadCiphertext) :
    candidatesAccept candidates (some ciphertext) = true ↔ CiphertextHit candidates ciphertext := by
  simp only [candidatesAccept, List.any_eq_true, beq_iff_eq, CiphertextHit]
  simpa only [exists_eq_right] using List.Vector.mem_iff_get (some ciphertext) candidates

/-- Exact real fresh-nonce validation reply, without a body-length requirement. -/
theorem realValidation_run_of_fresh (c : Pqxdh.Crypto) (key : CtxKey) (nonce : CtxNonce)
    (state : ModifiedNonceAeadHandlerState) (fresh : nonce ∉ state.usedNonces) :
    (modifiedNonceAeadSealOracle c key (validationInput nonce)).run state =
      pure (some (candidateCiphertext c key nonce),
        state.addSeal ⟨validationInput nonce, candidateCiphertext c key nonce⟩) := by
  simp [modifiedNonceAeadSealOracle_run, validationInput, candidateCiphertext, fresh]

/-- Random validation rejects used nonces and otherwise compares the complete independent body/tag sample. -/
theorem randomValidationContinuation_le (c : Pqxdh.Crypto) (nonce : CtxNonce) {qHash : ℕ}
    (probes : CtxKeyProbes qHash) (state : ModifiedNonceAeadHandlerState) :
    Pr{let x ← ((modifiedNonceAeadINDDollarRandomSealOracle (validationInput nonce)).run state >>= fun result =>
      pure (validationAccept c nonce probes result.1))}[x = true] ≤
      (qHash : ℝ≥0∞) * (((2 ^ 384 : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [bind_pure_comp _ ((modifiedNonceAeadINDDollarRandomSealOracle (validationInput nonce)).run state), prEvent_map]
  by_cases used : nonce ∈ state.usedNonces
  · simp [modifiedNonceAeadINDDollarRandomSealOracle, StateT.run, validationInput, used,
      validationAccept, candidatesAccept]
  · simp only [modifiedNonceAeadINDDollarRandomSealOracle, StateT.run, validationInput_nonce, used, ite_false]
    have bound := FullOutputValidationProbability.vector_le
      (sampleCiphertext (bodyBytes := (validationInput nonce).plaintext.length))
      sampleCiphertext_injective (candidateVector c nonce probes)
    have card : Fintype.card (FixedBytes (validationInput nonce).plaintext.length × FixedBytes 16) = 2 ^ 384 :=
      validationSample_card
    simpa only [SampleableType.prEvent_uniformSample_prod, sampleCiphertext, validationAccept,
      candidatesAccept_iff, CiphertextHit, prEvent_norm, card] using bound

/-- The deterministic scan visits at most the candidate-vector length. -/
theorem candidateVector_length (c : Pqxdh.Crypto) (nonce : CtxNonce) {qHash : ℕ}
    (probes : CtxKeyProbes qHash) : (candidateVector c nonce probes).toList.length = qHash :=
  List.Vector.toList_length _

/-- Number of populated local key candidates, including repetitions. -/
def localEncryptionCalls {qHash : ℕ} (probes : CtxKeyProbes qHash) : ℕ :=
  probes.toList.countP Option.isSome

/-- Plaintext bytes processed by the candidate-local encryptions; these are not primitive-oracle queries. -/
def localPlaintextBytes {qHash : ℕ} (probes : CtxKeyProbes qHash) : ℕ :=
  32 * localEncryptionCalls probes

/-- Conservative raw byte-comparison ledger. It retains both actual output lengths, including unusually long real replies. Constant slot traversal and primitive implementation work are separate costs. -/
def localComparisonBytes (c : Pqxdh.Crypto) (nonce : CtxNonce) {qHash : ℕ}
    (probes : CtxKeyProbes qHash) (response : Option ModifiedNonceAeadCiphertext) : ℕ :=
  match response with
  | none => 0
  | some reply =>
      ((candidateVector c nonce probes).toList.map fun candidate =>
        match candidate with
        | none => 0
        | some ciphertext => ciphertext.body.length + 16 + reply.body.length + 16).sum

theorem localEncryptionCalls_le {qHash : ℕ} (probes : CtxKeyProbes qHash) :
    localEncryptionCalls probes ≤ qHash := by
  simpa only [localEncryptionCalls, List.Vector.toList_length] using
    (List.countP_le_length (p := Option.isSome) (l := probes.toList))

theorem localPlaintextBytes_le {qHash : ℕ} (probes : CtxKeyProbes qHash) :
    localPlaintextBytes probes ≤ 32 * qHash :=
  Nat.mul_le_mul_left 32 (localEncryptionCalls_le probes)

/-- The random service rejects a reused validation nonce, preserving the handler state. -/
theorem randomValidation_run_of_used (nonce : CtxNonce) (state : ModifiedNonceAeadHandlerState)
    (used : nonce ∈ state.usedNonces) :
    (modifiedNonceAeadINDDollarRandomSealOracle (validationInput nonce)).run state = pure (none, state) := by
  simp only [modifiedNonceAeadINDDollarRandomSealOracle, StateT.run, validationInput_nonce, used, ite_true]

/-- Positive control: a genuine key candidate accepts the entire actual real response. -/
theorem realValidation_accepts_key (c : Pqxdh.Crypto) (key : CtxKey) (nonce : CtxNonce)
    {qHash : ℕ} (probes : CtxKeyProbes qHash) (hit : CtxKeyProbeHit key probes) :
    validationAccept c nonce probes (some (candidateCiphertext c key nonce)) = true :=
  (candidatesAccept_iff _ _).mpr (keyProbeHit_implies_ciphertextHit c key nonce probes hit)

end BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation

/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.validationInput_nonce' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.validationInput_nonce
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.validationPlaintext_length' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.validationPlaintext_length
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.sampleCiphertext_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.sampleCiphertext_injective
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.wrongLength_ne_sample' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.wrongLength_ne_sample
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.keyProbeHit_implies_ciphertextHit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.keyProbeHit_implies_ciphertextHit
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.validationSample_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.validationSample_card
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.randomSample_hit_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.randomSample_hit_le
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.candidatesAccept_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.candidatesAccept_iff
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.realValidation_run_of_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.realValidation_run_of_fresh
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.randomValidationContinuation_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.randomValidationContinuation_le
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.candidateVector_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.candidateVector_length
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.localEncryptionCalls_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.localEncryptionCalls_le
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.localPlaintextBytes_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.localPlaintextBytes_le
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.randomValidation_run_of_used' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.randomValidation_run_of_used

/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.realValidation_accepts_key' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation.realValidation_accepts_key

import BeaconcryptCore.Computational.AdaptiveCtxPlaintextQueryBounds
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputValidation

/-! Exact source and random-challenger byte bounds for the full-output validation sibling. -/
open OracleComp OracleSpec ENNReal
set_option warningAsError true
set_option autoImplicit false
namespace BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds
open CtxRomAuth CtxNonceAeadIntCtxt CtxNonceAeadIndDollar CtxNonceAeadIndDollarValidation
open AdaptiveRawNonceAead AdaptiveCtxLogSimulation AdaptiveCtxFullOutputValidation
open NonceAeadRandomQueryBounds
open AdaptiveCtxPlaintextQueryBounds (SourcePlaintextBound sourceClient_plaintext_bound)

/-- The additional primitive sealing request submits exactly 32 public validation bytes. -/
theorem validationSeal_plaintext_32 (nonce : CtxNonce) :
    PlaintextBound (queryModifiedNonceAeadSeal (CtxNonceAeadFullOutputValidation.validationInput nonce)) 32 := by
  exact (OracleComp.isQueryBound_query_iff (spec := ModifiedNonceAeadAdversarySpec)
    (.inr (CtxNonceAeadFullOutputValidation.validationInput nonce)) 32
    (fun query available => plaintextCost query ≤ available)
    (fun query available => available - plaintextCost query)).mpr (by simp [plaintextCost, CtxNonceAeadFullOutputValidation.validationInput, CtxNonceAeadFullOutputValidation.validationPlaintext])

/-- The distinct full-output validation adversary adds precisely its 32-byte public validation message to the submitted byte budget. -/
theorem validationReduction_plaintext_bound {Result : Type} (decode : AdaptiveCtxReceive.RawDecoder)
    (c : Pqxdh.Crypto) (adversary : OracleComp AdaptiveCtxReceive.ReceiveSpec Result)
    (qHash qBytes : ℕ) (bounded : SourcePlaintextBound adversary qBytes) :
    PlaintextBound (validationReduction decode c adversary qHash).main (qBytes + 32) := by
  unfold validationReduction
  exact plaintext_bind (sourceClient decode adversary) _ qBytes 32
    (sourceClient_plaintext_bound decode adversary qBytes bounded)
    (fun result => by
      simpa only [bind_pure_comp, PlaintextBound, OracleComp.isQueryBound_map_iff] using
        validationSeal_plaintext_32
          (chooseFreshCtxNonce (result.2.map (fun entry => entry.input.nonce))))

/-- The exact ordinary random validation challenger counts source coins, every digest miss, all submitted body bytes and one sixteen-byte tag per source or validation seal. It generates no hidden encryption key. -/
theorem validationRandom_uniform_bound {Result : Type} (decode : AdaptiveCtxReceive.RawDecoder)
    (c : Pqxdh.Crypto) (adversary : OracleComp AdaptiveCtxReceive.ReceiveSpec Result)
    (qCoins qHash qSeal qRaw qBytes : ℕ)
    (coinBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceUniform qCoins)
    (hashBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceHash qHash)
    (sealBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceSeal qSeal)
    (rawBound : adversary.IsQueryBoundP AdaptiveCtxReceive.IsRawQuery qRaw)
    (bytesBound : SourcePlaintextBound adversary qBytes) :
    (modifiedNonceAeadINDDollarRandomExp (validationReduction decode c adversary qHash)).IsTotalQueryBound
      (qCoins + 64 * (qHash + qSeal + qRaw) + (qBytes + 32) + 16 * (qSeal + 1)) :=
  randomExperiment_uniform_bound (validationReduction decode c adversary qHash)
    (qBytes + 32) (qSeal + 1) (qCoins + 64 * (qHash + qSeal + qRaw))
    (validationReduction_plaintext_bound decode c adversary qHash qBytes bytesBound)
    (validationReduction_seal_bound decode c adversary qHash qSeal sealBound)
    (validationReduction_uniform_bound decode c adversary qCoins qHash qSeal qRaw
      coinBound hashBound sealBound rawBound)

end BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds

/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds.validationSeal_plaintext_32' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds.validationSeal_plaintext_32
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound

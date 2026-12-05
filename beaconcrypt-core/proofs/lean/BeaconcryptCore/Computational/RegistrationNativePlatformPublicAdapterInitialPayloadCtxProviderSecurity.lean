-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderBounds
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds
/-! The actual executable initial-stage provider consumes the ordinary CTX privacy comparison with the new full-output validation reduction. It retains genuine attempt-indexed forgery losses and actual query/byte bills. Its random endpoint still requires the global source simulation and bit-independence proof before it can establish initial-payload confidentiality. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderSecurity
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
open CtxNonceAeadIntCtxt CtxNonceAeadIndDollarValidation
variable {P E A : Type}
variable (crypto : Pqxdh.Crypto) (selected : Nat) (knownKeys : Nat → CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.Spec A)
    (before : P) (event : A × P → Bool)

noncomputable def decision : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool :=
  event <$> RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider.client selected knownKeys allocation writer work before

noncomputable def real : ProbComp Bool :=
  Prod.fst <$> sourceGame true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
    (decision selected knownKeys allocation writer work before event)

noncomputable def random : ProbComp Bool :=
  AdaptiveCtxPrivacyGuard.randomView RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
    (decisionClient crypto (decision selected knownKeys allocation writer work before event))

/-- The fully constructed provider client uses full body-plus-tag validation and every real attempted forgery reduction. This local hop leaves the exact ordinary random endpoint visible. -/
theorem privacy (fallback : ModifiedNonceAeadForgery) (qHash qSeal qRaw : Nat)
    (hashBound : (decision selected knownKeys allocation writer work before event).IsQueryBoundP HashRoute qHash)
    (sealBound : (decision selected knownKeys allocation writer work before event).IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : (decision selected knownKeys allocation writer work before event).IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal ((real crypto selected knownKeys allocation writer work before event).boolDistance
      (random crypto selected knownKeys allocation writer work before event)) ≤
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage crypto
        (AdaptiveCtxFullOutputValidation.validationReduction RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
          (decisionClient crypto (decision selected knownKeys allocation writer work before event)) qHash)) +
      (qHash : ℝ≥0∞) * (((2 ^ 384 : Nat) : ℝ≥0∞))⁻¹ +
      2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage crypto
        (AdaptiveRawNonceAead.indexedReduction (baseDecoder RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode) fallback
          (AdaptiveCtxReceive.wrapped RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
            (decisionClient crypto (decision selected knownKeys allocation writer work before event))) index) +
      (qRaw : ℝ≥0∞) / (2 ^ 512 : Nat) +
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage crypto
        (AdaptiveCtxPrivacyGuard.viewReduction RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
          (decisionClient crypto (decision selected knownKeys allocation writer work before event)))) := by
  unfold real random
  rw [source_view, AdaptiveCtxSharedModes.real_view_eq]
  apply AdaptiveCtxFullOutputPublicBounds.canonical_random_advantage_bound
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto fallback
    (decisionClient crypto (decision selected knownKeys allocation writer work before event)) qHash qSeal qRaw
  · exact (isQueryBoundP_map_iff _ _ _).mpr (hash_bound crypto _ qHash hashBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound crypto _ AdaptiveCtxSharedTarget.forward_seal_class _ qSeal sealBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound crypto _ AdaptiveCtxSharedTarget.forward_raw_class _ qRaw rawBound initialReduction)
  · exact small

/-- The validation encryption replaces its predecessor: one extra seal, 32 plaintext bytes and the exact source/challenger uniform counts. Known-key local work forwards its actual hash queries to the same challenger. -/
theorem validation_bills (qUniform qHash qSeal qRaw qBytes : Nat)
    (uniformBound : (decision selected knownKeys allocation writer work before event).IsQueryBoundP UniformRoute qUniform)
    (hashBound : (decision selected knownKeys allocation writer work before event).IsQueryBoundP HashRoute qHash)
    (sealBound : (decision selected knownKeys allocation writer work before event).IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : (decision selected knownKeys allocation writer work before event).IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (bytesBound : PlaintextBound (decision selected knownKeys allocation writer work before event) qBytes) :
    (AdaptiveCtxFullOutputValidation.validationReduction RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
      (decisionClient crypto (decision selected knownKeys allocation writer work before event)) qHash).main.IsQueryBoundP
        AdaptiveRawNonceAead.IsPrimitiveUniformQuery (qUniform + 64 * (qHash + qSeal + qRaw)) ∧
    (AdaptiveCtxFullOutputValidation.validationReduction RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
      (decisionClient crypto (decision selected knownKeys allocation writer work before event)) qHash).main.IsQueryBoundP
        IsModifiedNonceAeadSealQuery (qSeal + 1) ∧
    NonceAeadRandomQueryBounds.PlaintextBound
      (AdaptiveCtxFullOutputValidation.validationReduction RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
        (decisionClient crypto (decision selected knownKeys allocation writer work before event)) qHash).main (qBytes + 32) ∧
    (modifiedNonceAeadINDDollarRealExp crypto
      (AdaptiveCtxFullOutputValidation.validationReduction RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
        (decisionClient crypto (decision selected knownKeys allocation writer work before event)) qHash)).IsTotalQueryBound
      (32 + (qUniform + 64 * (qHash + qSeal + qRaw))) ∧
    (modifiedNonceAeadINDDollarRandomExp
      (AdaptiveCtxFullOutputValidation.validationReduction RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto
        (decisionClient crypto (decision selected knownKeys allocation writer work before event)) qHash)).IsTotalQueryBound
      (qUniform + 64 * (qHash + qSeal + qRaw) + (qBytes + 32) + 16 * (qSeal + 1)) := by
  let compiled := decision selected knownKeys allocation writer work before event
  let ordinary := decisionClient crypto compiled
  have bounds := decision_budgets crypto compiled qUniform qHash qSeal qRaw uniformBound hashBound sealBound rawBound
  have bytes := decision_plaintext_bound crypto compiled qBytes bytesBound
  exact ⟨AdaptiveCtxFullOutputValidation.validationReduction_uniform_bound _ crypto ordinary
      qUniform qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputValidation.validationReduction_seal_bound _ crypto ordinary qHash qSeal bounds.2.2.1,
    AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound _ crypto ordinary qHash qBytes bytes,
    AdaptiveCtxFullOutputValidation.validationReal_uniform_bound _ crypto ordinary
      qUniform qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound _ crypto ordinary
      qUniform qHash qSeal qRaw qBytes bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 bytes⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderSecurity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderSecurity.privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderSecurity.privacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderSecurity.validation_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderSecurity.validation_bills

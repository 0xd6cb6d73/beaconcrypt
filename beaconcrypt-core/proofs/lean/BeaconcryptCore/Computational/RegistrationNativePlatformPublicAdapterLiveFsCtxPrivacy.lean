-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
/-! The dynamic known-key full-output CTX bound uses a finite one-unit fallback if the public seal allowance reaches the nonce-counter limit. Normal budgets retain the exact constructed full-output primitive losses. This is the generic CTX reduction bound; the actual live client and public bills remain separate source obligations. -/
open OracleComp OracleSpec
open scoped ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterHybridArithmetic

/-- Explicit finite fallback outside the ordinary CTX nonce-counter allowance. -/
noncomputable def loss (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
    (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool) (qHash qSeal qRaw : Nat) : ENNReal :=
  if qSeal < 2 ^ 96 then
    RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.loss decode crypto fallback client qHash qRaw
  else 1

/-- The full-output CTX comparison retains all five concrete primitive terms under normal budgets and has no infinite counter residual. -/
theorem privacy (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
    (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool) (qHash qSeal qRaw : Nat)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw) :
    ENNReal.ofReal ((Prod.fst <$> AdaptiveCtxDynamicKnownKeys.sourceGame true decode crypto client).boolDistance
      (AdaptiveCtxPrivacyGuard.randomView decode (AdaptiveCtxDynamicKnownKeys.decisionClient crypto client))) ≤
      loss decode crypto fallback client qHash qSeal qRaw := by
  unfold loss
  split
  · exact RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy decode crypto fallback client
      qHash qSeal qRaw hashBound sealBound rawBound (by assumption)
  · apply boolDistance_of_close
    constructor
    · exact (MeasureTheory.measure_le_one _ _).trans le_add_self
    · exact (MeasureTheory.measure_le_one _ _).trans le_add_self

/-- Every term is finite for the named concrete reductions and finite public query allowances. -/
theorem loss_ne_top (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
    (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool) (qHash qSeal qRaw : Nat) :
    loss decode crypto fallback client qHash qSeal qRaw ≠ ⊤ := by
  unfold loss
  split
  · unfold RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.loss
    have hashNonzero : ((2 ^ 384 : Nat) : ENNReal) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ (by norm_num)
    have rawNonzero : ((2 ^ 512 : Nat) : ENNReal) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ (by norm_num)
    simp only [ENNReal.add_ne_top]
    refine ⟨⟨⟨⟨ENNReal.ofReal_ne_top, ?_⟩, ?_⟩, ?_⟩, ENNReal.ofReal_ne_top⟩
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hashNonzero)
    · apply ENNReal.mul_ne_top (by norm_num)
      apply ENNReal.sum_ne_top.mpr
      intro index _
      exact prEvent_ne_top _
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) rawNonzero
  · simp

#guard_full_output_values privacy includes [RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy,
  AdaptiveCtxFullOutputValidation.validationReduction]
#guard_full_output_values privacy excludes [AdaptiveCtxPrefixValidation.validationReduction]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.privacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss_ne_top

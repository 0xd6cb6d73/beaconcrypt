-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyDistance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyBounds

/-! Generic full-output CTX privacy with every target-key alias retained until the CTX comparison.

The real key-retaining decision lies between the canonical decision without a probe hit and the ordinary real source decision. The lower endpoint uses one privacy comparison plus the accepted alias term; the upper endpoint uses the existing privacy theorem. Taking one direction from each endpoint charges those terms once, with no added transfer loss. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterHybridArithmetic

/-- The exact real key-retaining decision is close to the same probing client's ordinary random view, with no additional loss. -/
theorem privacy_alias {R : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (run : OracleComp Spec R)
    (cands : R → List CtxKey) (decision : R → Bool) (qHash qSeal qRaw qProbe : Nat)
    (hashBound : (probingClient run cands decision).IsQueryBoundP HashRoute qHash)
    (sealBound : (probingClient run cands decision).IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : (probingClient run cands decision).IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (count : ∀ z ∈ support (joint decode crypto run), (cands z.2).length ≤ qProbe) :
    ENNReal.ofReal |(Pr{let z ← joint decode crypto run}[(decision z.2 && !decide (z.1 ∈ cands z.2)) = true]).toReal -
      (Pr{let b ← AdaptiveCtxPrivacyGuard.randomView decode (decisionClient crypto (probingClient run cands decision))}[b = true]).toReal| ≤
      RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss decode crypto fallback
        (probingClient run cands decision) qHash qSeal qRaw +
      RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss decode crypto
        (probingClient run cands decision) qProbe qSeal := by
  let client := probingClient run cands decision
  let B := decisionClient crypto client
  let aGame : ProbComp Bool := (fun z => decision z.2 && !decide (z.1 ∈ cands z.2)) <$> joint decode crypto run
  let bGame := probeDecision qProbe <$> (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
    AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto B)
  let cGame := AdaptiveCtxPrivacyGuard.randomView decode B
  let dGame := Prod.fst <$> sourceGame true decode crypto client
  let privacyLoss := RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss decode crypto fallback client qHash qSeal qRaw
  let aliasLoss := RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss decode crypto client qProbe qSeal
  suffices bounded : ENNReal.ofReal (aGame.boolDistance cGame) ≤ privacyLoss + aliasLoss by
    simpa only [aGame, cGame, B, client, privacyLoss, aliasLoss, ProbComp.boolDistance,
      ← prEvent_eq_evalDist_singleton _ true, prEvent_map] using bounded
  have lowerMass : 𝒟[bGame] {true} ≤ 𝒟[aGame] {true} := by
    rw [← prEvent_eq_evalDist_singleton bGame true, ← prEvent_eq_evalDist_singleton aGame true]
    simp only [bGame, aGame, prEvent_map]
    simp only [probeDecision, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    simpa only [prEvent_map] using canonical_lower decode crypto run cands decision qProbe count
  have upperMass : 𝒟[aGame] {true} ≤ 𝒟[dGame] {true} := by
    rw [← prEvent_eq_evalDist_singleton aGame true, ← prEvent_eq_evalDist_singleton dGame true]
    simp only [aGame, dGame, prEvent_map, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    simpa only [prEvent_map] using joint_upper decode crypto run cands decision
  have upperClose : Close (𝒟[dGame] {true}) (𝒟[cGame] {true}) (privacyLoss + aliasLoss) :=
    (close_of_boolDistance dGame cGame privacyLoss
      (RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.privacy decode crypto fallback client
        qHash qSeal qRaw hashBound sealBound rawBound)).mono le_self_add
  by_cases small : qSeal < 2 ^ 96
  · have lowerClose := close_of_boolDistance bGame cGame (privacyLoss + aliasLoss)
      (canonical_mask_privacy decode crypto fallback client qHash qSeal qRaw qProbe hashBound sealBound rawBound small)
    exact boolDistance_of_close aGame cGame (privacyLoss + aliasLoss)
      ⟨upperMass.trans upperClose.1, lowerClose.2.trans (add_le_add lowerMass le_rfl)⟩
  · have trivialBound : ENNReal.ofReal (aGame.boolDistance cGame) ≤ 1 := by
      apply boolDistance_of_close
      constructor <;> exact (MeasureTheory.measure_le_one _ _).trans le_add_self
    refine trivialBound.trans ?_
    simpa only [privacyLoss, RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss, ite_eq_right small] using
      (le_self_add : (1 : ENNReal) ≤ 1 + aliasLoss)

#guard_full_output_values privacy_alias includes [
  RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctx_alias_bound,
  AdaptiveCtxFullOutputValidation.validationReduction]
#guard_full_output_values privacy_alias excludes [AdaptiveCtxPrefixValidation.validationReduction]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.privacy_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.privacy_alias

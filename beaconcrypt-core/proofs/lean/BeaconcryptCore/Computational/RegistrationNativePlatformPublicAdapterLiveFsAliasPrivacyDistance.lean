-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyJoint

/-! The logged full-output alias comparison spends the existing privacy terms once.

The canonical decision without a probe hit moves to the logged game, drops that probe conjunct using the accepted alias bound, and then follows the existing replay and random-view comparisons. The resulting bound has exactly the original privacy loss plus the accepted alias loss at the same probing client. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterHybridArithmetic

/-- A Boolean observation cannot increase the complete discrete game distance. -/
theorem observe_distance {X : Type} (p q : ProbComp X) (event : X → Bool) :
    ENNReal.ofReal ((event <$> p).boolDistance (event <$> q)) ≤ ENNReal.ofReal (discreteDistance p q) := by
  exact ENNReal.ofReal_le_ofReal
    ((boolDistance_le_discreteDistance _ _).trans (discreteDistance_map_le event p q))

/-- Dropping one Boolean conjunct costs at most its failure event in that same game. -/
theorem drop_gap {X : Type} (computation : ProbComp X) (ok bad : X → Bool) :
    ((fun x => ok x && !bad x) <$> computation).boolDistance (ok <$> computation) ≤
      Pr{let y ← bad <$> computation}[y = true].toReal := by
  rw [ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton _ true,
    ← prEvent_eq_evalDist_singleton _ true, prEvent_map, prEvent_map, prEvent_map]
  have lower : Pr{let x ← computation}[(ok x && !bad x) = true] ≤ Pr{let x ← computation}[ok x = true] :=
    prEvent_mono _ _ _ fun x hx => by
      simp only [Bool.and_eq_true] at hx
      exact hx.1
  have upper : Pr{let x ← computation}[ok x = true] ≤
      Pr{let x ← computation}[bad x = true] + Pr{let x ← computation}[(ok x && !bad x) = true] := by
    refine (prEvent_le_prEvent_add_prEvent_and_not computation (fun x => ok x = true)
      (fun x => bad x = true)).trans (add_le_add le_rfl (prEvent_mono _ _ _ fun x hx => ?_))
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
    exact ⟨hx.1, by simpa using hx.2⟩
  have lowerReal := ENNReal.toReal_mono (prEvent_ne_top _) lower
  have upperReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩) upper
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at upperReal
  rw [abs_le]
  constructor <;> linarith

/-- The original Boolean decision with the existing full-output probe event excluded. -/
noncomputable def probeDecision (qProbe : Nat) (x : CtxKey × (Bool × ReceiveState)) : Bool :=
  x.2.1 && !@decide (AdaptiveCtxFullOutputValidation.ProbeEvent qProbe x) (Classical.propDecidable _)

/-- The masked canonical decision reaches the ordinary random view for exactly the existing privacy and alias losses. -/
theorem canonical_mask_privacy (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (client : OracleComp Spec Bool)
    (qHash qSeal qRaw qProbe : Nat)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal
      ((probeDecision qProbe <$> (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
        AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (decisionClient crypto client))).boolDistance
          (AdaptiveCtxPrivacyGuard.randomView decode (decisionClient crypto client))) ≤
      RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss decode crypto fallback client qHash qSeal qRaw +
        RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss decode crypto client qProbe qSeal := by
  let B := decisionClient crypto client
  let K := AdaptiveCtxFullOutputValidation.canonicalProjection <$>
    AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto B
  let L := AdaptiveCtxLogSimulation.retainedLoggedGame decode crypto B
  let T := AdaptiveCtxAliasCoupling.retainedReplayGame decode crypto B
  let C := AdaptiveCtxPrivacyGuard.randomView decode B
  let accept : CtxKey × (Bool × ReceiveState) → Bool := fun x => x.2.1
  let bad : CtxKey × (Bool × ReceiveState) → Bool := fun x =>
    @decide (AdaptiveCtxFullOutputValidation.ProbeEvent qProbe x) (Classical.propDecidable _)
  have hashB : B.IsQueryBoundP SourceHash qHash :=
    (isQueryBoundP_map_iff _ _ _).mpr (hash_bound crypto _ qHash hashBound initialReduction)
  have sealB : B.IsQueryBoundP SourceSeal qSeal :=
    (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound crypto _ AdaptiveCtxSharedTarget.forward_seal_class _ qSeal sealBound initialReduction)
  have rawB : B.IsQueryBoundP IsRawQuery qRaw :=
    (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound crypto _ AdaptiveCtxSharedTarget.forward_raw_class _ qRaw rawBound initialReduction)
  have canonical := (observe_distance K L (probeDecision qProbe)).trans
    (AdaptiveCtxFullOutputValidation.canonical_distance_le_indDollar_add_two_intctxt
      decode crypto fallback B qHash qSeal qRaw hashB sealB rawB small)
  have aliasBound : ENNReal.ofReal ((probeDecision qProbe <$> L).boolDistance (accept <$> L)) ≤
      RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss decode crypto client qProbe qSeal := by
    have gap := ENNReal.ofReal_le_ofReal (drop_gap L accept bad)
    rw [ENNReal.ofReal_toReal (prEvent_ne_top _)] at gap
    refine gap.trans ?_
    simpa only [prEvent_map, bad, decide_eq_true_eq, L, B] using
      (RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctx_alias_bound decode crypto client qProbe qSeal sealBound)
  have fullReplay := AdaptiveCtxAliasCoupling.retained_distance_bound decode crypto B qRaw rawB
  rw [AdaptiveCtxLoggedSource.retainedDirectLoggedGame_eq_client] at fullReplay
  have replay := (observe_distance L T accept).trans fullReplay
  have random : ENNReal.ofReal ((accept <$> T).boolDistance C) ≤
      ENNReal.ofReal (CtxNonceAeadIndDollarValidation.modifiedNonceAeadINDDollarAdvantage crypto
        (AdaptiveCtxPrivacyGuard.viewReduction decode B)) :=
    le_of_eq (congrArg ENNReal.ofReal (AdaptiveCtxPrivacyGuard.replay_random_advantage decode crypto B))
  have chain := (((close_of_boolDistance _ _ _ canonical).trans
    (close_of_boolDistance _ _ _ aliasBound)).trans (close_of_boolDistance _ _ _ replay)).trans
      (close_of_boolDistance _ _ _ random)
  apply boolDistance_of_close
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss, ite_eq_left small,
    RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.loss, B, K, C,
    add_assoc, add_comm, add_left_comm] using chain

#guard_full_output_values canonical_mask_privacy includes [
  RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctx_alias_bound,
  AdaptiveCtxFullOutputValidation.validationReduction]
#guard_full_output_values canonical_mask_privacy excludes [AdaptiveCtxPrefixValidation.validationReduction]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.observe_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.observe_distance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.drop_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.drop_gap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_mask_privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_mask_privacy

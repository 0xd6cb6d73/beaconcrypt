import BeaconcryptCore.Computational.AdaptiveCtxPrivacyGuard
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds

/-! Full-output bounds for the existing canonical/replay observations. The source and alias games retain their exact definitions. -/
open OracleComp OracleSpec ENNReal
set_option warningAsError true
set_option autoImplicit false
namespace BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds
open CtxRomAuth CtxNonceAeadIntCtxt CtxNonceAeadIndDollarValidation
open AdaptiveCtxReceive AdaptiveCtxAliasCoupling AdaptiveCtxLogSimulation AdaptiveCtxPrivacyGuard AdaptiveCtxLoggedSource

/-- Canonical shared-ROM adaptive CTX is close to full-tuple replay-only opening with the existing conventional reduction, both explicit integrity sums, the public-prefix term and one qRaw/2^512 private-guess term. -/
theorem canonical_replay_distance_bound {Result : Type} (decode : RawDecoder) (c : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (adversary : OracleComp ReceiveSpec Result)
    (qHash qSeal qRaw : ℕ)
    (hashBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceHash qHash)
    (sealBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceSeal qSeal)
    (rawBound : adversary.IsQueryBoundP AdaptiveCtxReceive.IsRawQuery qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal (discreteDistance
      (AdaptiveCtxPrefixValidation.canonicalProjection <$> AdaptiveCtxPrefixValidation.retainedCanonicalGame decode c adversary)
      (retainedReplayGame decode c adversary)) ≤
        ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c
          (AdaptiveCtxFullOutputValidation.validationReduction decode c adversary qHash)) +
        (qHash : ℝ≥0∞) * (((2 ^ 384 : ℕ) : ℝ≥0∞))⁻¹ +
        2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage c
          (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback (wrapped decode adversary) index) +
        (qRaw : ℝ≥0∞) / (2 ^ 512 : ℕ) := by
  have canonical := AdaptiveCtxFullOutputValidation.canonical_distance_le_indDollar_add_two_intctxt
    decode c fallback adversary qHash qSeal qRaw hashBound sealBound rawBound small
  rw [← retainedDirectLoggedGame_eq_client] at canonical
  have aliasBound := retained_distance_bound decode c adversary qRaw rawBound
  have triangle := ENNReal.ofReal_le_ofReal (discreteDistance_triangle
    (AdaptiveCtxPrefixValidation.canonicalProjection <$> AdaptiveCtxPrefixValidation.retainedCanonicalGame decode c adversary)
    (retainedDirectLoggedGame decode c adversary) (retainedReplayGame decode c adversary))
  rw [ENNReal.ofReal_add (discreteDistance_nonneg _ _) (discreteDistance_nonneg _ _)] at triangle
  exact triangle.trans (add_le_add canonical aliasBound)

/-- Contracting the complete canonical/replay coupling to the actual adversary decision retains every previously charged integrity, prefix and alias term. -/
theorem canonical_replay_advantage_bound (decode : RawDecoder) (c : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (adversary : OracleComp ReceiveSpec Bool)
    (qHash qSeal qRaw : ℕ)
    (hashBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceHash qHash)
    (sealBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceSeal qSeal)
    (rawBound : adversary.IsQueryBoundP AdaptiveCtxReceive.IsRawQuery qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal ((canonicalView decode c adversary).boolDistance (replayView decode c adversary)) ≤
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c
        (AdaptiveCtxFullOutputValidation.validationReduction decode c adversary qHash)) +
      (qHash : ℝ≥0∞) * (((2 ^ 384 : ℕ) : ℝ≥0∞))⁻¹ +
      2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage c
        (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback (wrapped decode adversary) index) +
      (qRaw : ℝ≥0∞) / (2 ^ 512 : ℕ) := by
  let left := AdaptiveCtxPrefixValidation.canonicalProjection <$>
    AdaptiveCtxPrefixValidation.retainedCanonicalGame decode c adversary
  let right := retainedReplayGame decode c adversary
  let decision := fun result : CtxKey × (Bool × AdaptiveCtxReceive.ReceiveState) => result.2.1
  have variation := (abs_prEvent_toReal_sub_le_discreteDistance (decision <$> left) (decision <$> right)).trans
    (discreteDistance_map_le decision left right)
  have projected : (canonicalView decode c adversary).boolDistance (replayView decode c adversary) ≤
      discreteDistance left right := by
    simpa only [ProbComp.boolDistance, canonicalView, replayView, left, right, decision,
      Functor.map_map, AdaptiveCtxPrefixValidation.canonicalProjection, Prod.map_apply,
      Function.comp_def, Prod.map_fst, id_eq, ← prEvent_eq_evalDist_singleton] using variation
  exact (ENNReal.ofReal_le_ofReal projected).trans
    (canonical_replay_distance_bound decode c fallback adversary qHash qSeal qRaw
      hashBound sealBound rawBound small)

/-- Adaptive one-key ciphertext privacy against the explicit ordinary-random replay simulation. Both ordinary IND$ reductions and the same doubled indexed integrity family remain explicit. -/
theorem canonical_random_advantage_bound (decode : RawDecoder) (c : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (adversary : OracleComp ReceiveSpec Bool)
    (qHash qSeal qRaw : ℕ)
    (hashBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceHash qHash)
    (sealBound : adversary.IsQueryBoundP AdaptiveCtxQueryBounds.SourceSeal qSeal)
    (rawBound : adversary.IsQueryBoundP AdaptiveCtxReceive.IsRawQuery qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal ((canonicalView decode c adversary).boolDistance (randomView decode adversary)) ≤
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c
        (AdaptiveCtxFullOutputValidation.validationReduction decode c adversary qHash)) +
      (qHash : ℝ≥0∞) * (((2 ^ 384 : ℕ) : ℝ≥0∞))⁻¹ +
      2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage c
        (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback (wrapped decode adversary) index) +
      (qRaw : ℝ≥0∞) / (2 ^ 512 : ℕ) +
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c (viewReduction decode adversary)) := by
  have triangle := ENNReal.ofReal_le_ofReal (ProbComp.boolDistance_triangle
    (canonicalView decode c adversary) (replayView decode c adversary) (randomView decode adversary))
  rw [ENNReal.ofReal_add
    (show 0 ≤ (canonicalView decode c adversary).boolDistance (replayView decode c adversary)
      from abs_nonneg _)
    (show 0 ≤ (replayView decode c adversary).boolDistance (randomView decode adversary)
      from abs_nonneg _), replay_random_advantage] at triangle
  exact triangle.trans (add_le_add
    (canonical_replay_advantage_bound decode c fallback adversary qHash qSeal qRaw
      hashBound sealBound rawBound small) le_rfl)

end BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds

/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds.canonical_replay_distance_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds.canonical_replay_distance_bound
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds.canonical_replay_advantage_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds.canonical_replay_advantage_bound
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds.canonical_random_advantage_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds.canonical_random_advantage_bound

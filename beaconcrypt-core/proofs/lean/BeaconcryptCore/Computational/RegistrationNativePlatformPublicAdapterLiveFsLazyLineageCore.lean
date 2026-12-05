-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RawCtxSelectedParentCandidates
import BeaconcryptCore.Computational.RawCtxBadEventMixture

/-! Generic six-term hop for one hidden ratchet chain, used by every live forward-secrecy lineage hop. A context is sampled, then a complete uniform parent cell; its next chain is the hidden coordinate. A target-free continuation `observed` receives only the context, the parent's retained address and material, and a child cell: in the actual game the child is the production cell of the hidden chain, in the random game it is an independent uniform cell. The final event is the continuation's own decision `ok` together with the world-side check that the hidden chain is not among the continuation's candidate values `cands`; the continuation itself cannot evaluate that check.

`core_bound` bounds the distance of the two games by the Extract and HMAC advantages of the existing constructed reductions for two target-free observers (the decision observer and the full-preimage alias tester), the finite-image term `2^-352` and the delayed-guess term `qCand/2^256`. It combines `RawCtxSelectedParentSecrecy.primitive_bound`, `RawCtxSelectedParentCandidates.real_bound` and `RawCtxSelectedParentCandidates.uniform_bound` through `RawCtxBadEventMixture.bind_bound`. The only premises are the functional HKDF contract `SourceFullCorrect` and a candidate-count resource bound. The resource bills of both reductions and of all challenger worlds are stated at the end. -/

open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry

variable {Context Result : Type}

/-- The private event: the target-free decision holds and the hidden chain is not a candidate. -/
def privateDecision (ok : Result → Bool) (cands : Result → List RootOutput) (target : RootOutput)
    (result : Result) : Bool :=
  ok result && !decide (target ∈ cands result)

/-- Real child: the child cell is the production cell of the hidden next chain of the parent. -/
noncomputable def privateActual (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observed : Context × Entry → FullOutput → ProbComp Result)
    (ok : Result → Bool) (cands : Result → List RootOutput) : ProbComp Bool := do
  let pair ← RawCtxSelectedParentCandidates.sample sample address
  privateDecision ok cands pair.2 <$> observed pair.1 (RawCtxFullPreimageTester.production source pair.2)

/-- Independent child: the child cell is a fresh uniform cell; the event still checks the parent's hidden chain. -/
noncomputable def privateRandom (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observed : Context × Entry → FullOutput → ProbComp Result)
    (ok : Result → Bool) (cands : Result → List RootOutput) : ProbComp Bool := do
  let pair ← RawCtxSelectedParentCandidates.sample sample address
  let child ← $ᵗ FullOutput
  privateDecision ok cands pair.2 <$> observed pair.1 child

/-- The target-free decision observer. -/
noncomputable def observer (observed : Context × Entry → FullOutput → ProbComp Result)
    (ok : Result → Bool) : FullObserver (Context × Entry) :=
  fun context output => ok <$> observed context output

/-- The target-free full-preimage alias tester on the candidates of the unchanged continuation. -/
noncomputable def tester (source : FixedHkdfSha512NoSaltSource)
    (observed : Context × Entry → FullOutput → ProbComp Result) (cands : Result → List RootOutput) :
    FullObserver (Context × Entry) :=
  RawCtxFullPreimageTester.tester (RawCtxFullPreimageTester.production source) observed cands

/-- Extract advantage of the existing constructed reduction for `observe` at the actual parent sampler. -/
noncomputable def extractLoss (hmac : HmacSha512) (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observe : FullObserver (Context × Entry)) : ℝ :=
  (extractRealGame hmac (RawCtxSelectedParentSecrecy.joint sample address)
    (fullExtractReduction hmac .ratchet observe)).boolDistance
    (extractUniformGame (RawCtxSelectedParentSecrecy.joint sample address)
      (fullExtractReduction hmac .ratchet observe))

/-- Ordinary HMAC-PRF advantage of the existing constructed reduction for `observe` at the actual parent sampler. -/
noncomputable def hmacLoss (hmac : HmacSha512) (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observe : FullObserver (Context × Entry)) : ℝ :=
  (hmacPrfRealGame hmac (fullExpandReduction .ratchet
    (RawCtxSelectedParentSecrecy.joint sample address) observe)).boolDistance
    (hmacPrfRandomGame (fullExpandReduction .ratchet
      (RawCtxSelectedParentSecrecy.joint sample address) observe))

/-- Selects the decision observer (`false`) or the alias tester (`true`) for the shared resource bills. -/
noncomputable def reductionObserver (source : FixedHkdfSha512NoSaltSource)
    (observed : Context × Entry → FullOutput → ProbComp Result) (ok : Result → Bool)
    (cands : Result → List RootOutput) (forTester : Bool) : FullObserver (Context × Entry) :=
  if forTester then tester source observed cands else observer observed ok

/-- Dropping one conjunct changes the success mass by at most that conjunct's failure probability. -/
private theorem local_gap (computation : ProbComp Result) (ok : Result → Bool)
    (cands : Result → List RootOutput) (target : RootOutput) :
    (privateDecision ok cands target <$> computation).boolDistance (ok <$> computation) ≤
      Pr{let x ← (fun result => decide (target ∈ cands result)) <$> computation}[x = true].toReal := by
  rw [ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton _ true,
    ← prEvent_eq_evalDist_singleton _ true, prEvent_map, prEvent_map, prEvent_map]
  have lower : Pr{let r ← computation}[privateDecision ok cands target r = true] ≤
      Pr{let r ← computation}[ok r = true] :=
    prEvent_mono _ _ _ fun r hr => by
      simp only [privateDecision, Bool.and_eq_true] at hr
      exact hr.1
  have upper : Pr{let r ← computation}[ok r = true] ≤
      Pr{let r ← computation}[decide (target ∈ cands r) = true] +
        Pr{let r ← computation}[privateDecision ok cands target r = true] := by
    refine (prEvent_le_prEvent_add_prEvent_and_not computation (fun r => ok r = true)
      (fun r => decide (target ∈ cands r) = true)).trans
        (add_le_add le_rfl (prEvent_mono _ _ _ fun r hr => ?_))
    simp only [privateDecision, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hr ⊢
    exact hr
  have lowerReal := ENNReal.toReal_mono (prEvent_ne_top _) lower
  have upperReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩) upper
  rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at upperReal
  rw [abs_le]
  constructor <;> linarith

/-- Real child: the private event and the decision observer differ by the real candidate event. -/
private theorem actual_route (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observed : Context × Entry → FullOutput → ProbComp Result)
    (ok : Result → Bool) (cands : Result → List RootOutput) :
    (privateActual source sample address observed ok cands).boolDistance
      (RawCtxSelectedParentSecrecy.actual source sample address (observer observed ok)) ≤
      Pr{let pair ← RawCtxFullPreimageTester.actual (RawCtxFullPreimageTester.production source)
          (RawCtxSelectedParentCandidates.sample sample address) observed}[pair.1 ∈ cands pair.2].toReal := by
  have bound := RawCtxBadEventMixture.bind_bound (RawCtxSelectedParentCandidates.sample sample address)
    (fun pair => privateDecision ok cands pair.2 <$>
      observed pair.1 (RawCtxFullPreimageTester.production source pair.2))
    (fun pair => observer observed ok pair.1 (RawCtxFullPreimageTester.production source pair.2))
    (fun pair => (fun result => decide (pair.2 ∈ cands result)) <$>
      observed pair.1 (RawCtxFullPreimageTester.production source pair.2))
    (fun pair => local_gap _ ok cands pair.2)
  have event : Pr{let x ← (RawCtxSelectedParentCandidates.sample sample address >>= fun pair =>
        (fun result => decide (pair.2 ∈ cands result)) <$>
          observed pair.1 (RawCtxFullPreimageTester.production source pair.2))}[x = true] =
      Pr{let pair ← RawCtxFullPreimageTester.actual (RawCtxFullPreimageTester.production source)
          (RawCtxSelectedParentCandidates.sample sample address) observed}[pair.1 ∈ cands pair.2] := by
    rw [RawCtxFullPreimageTester.actual]
    refine prEvent_bind_congr _ _ _ _ _ fun pair => ?_
    obtain ⟨context, target⟩ := pair
    dsimp only
    rw [prEvent_map, prEvent_map]
    exact prEvent_congr _ _ _ fun result => by simp only [decide_eq_true_eq]
  rw [← event]
  refine le_of_eq_of_le ?_ bound
  simp only [privateActual, RawCtxSelectedParentSecrecy.actual, RawCtxSelectedParentCandidates.sample,
    RawCtxFullPreimageTester.production, bind_assoc, pure_bind]

private noncomputable def pairs (sample : ProbComp Context) (address : Context → JointKdfAddress) :
    ProbComp (((Context × Entry) × RootOutput) × FullOutput) := do
  let pair ← RawCtxSelectedParentCandidates.sample sample address
  let output ← $ᵗ FullOutput
  pure (pair, output)

/-- Independent child: the private event and the independent Extract world differ by the delayed candidate event. -/
private theorem random_route (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observed : Context × Entry → FullOutput → ProbComp Result)
    (ok : Result → Bool) (cands : Result → List RootOutput) :
    (privateRandom sample address observed ok cands).boolDistance
      (RawCtxSelectedParentSecrecy.random sample address (observer observed ok)) ≤
      Pr{let pair ← RawCtxSelectedParentCandidates.uniform sample address observed}[pair.1 ∈ cands pair.2].toReal := by
  have bound := RawCtxBadEventMixture.bind_bound (pairs sample address)
    (fun value => privateDecision ok cands value.1.2 <$> observed value.1.1 value.2)
    (fun value => observer observed ok value.1.1 value.2)
    (fun value => (fun result => decide (value.1.2 ∈ cands result)) <$> observed value.1.1 value.2)
    (fun value => local_gap _ ok cands value.1.2)
  have leftEq : pairs sample address >>=
      (fun value => privateDecision ok cands value.1.2 <$> observed value.1.1 value.2) =
      privateRandom sample address observed ok cands := by
    simp only [pairs, privateRandom, bind_assoc, pure_bind]
  have rightEq : pairs sample address >>= (fun value => observer observed ok value.1.1 value.2) =
      RawCtxSelectedParentSecrecy.random sample address (observer observed ok) := by
    simp only [pairs, RawCtxSelectedParentSecrecy.random, independentFullGame, RawCtxSelectedParentSecrecy.joint,
      RawCtxSelectedParentCandidates.sample, bind_assoc, pure_bind]
  have event : Pr{let x ← (pairs sample address >>= fun value =>
            (fun result => decide (value.1.2 ∈ cands result)) <$> observed value.1.1 value.2)}[x = true] =
      Pr{let pair ← RawCtxSelectedParentCandidates.uniform sample address observed}[pair.1 ∈ cands pair.2] := by
    simp only [pairs, RawCtxSelectedParentCandidates.uniform, RawCtxSelectedParentSampler.original,
      RawCtxSelectedParentCandidates.sample, bind_assoc, pure_bind]
    refine prEvent_bind_congr _ _ _ _ _ fun context => ?_
    refine prEvent_bind_congr _ _ _ _ _ fun parent => ?_
    refine prEvent_bind_congr _ _ _ _ _ fun child => ?_
    rw [prEvent_map, bind_pure_comp, prEvent_map]
    exact prEvent_congr _ _ _ fun result => by simp only [decide_eq_true_eq]
  rw [leftEq, rightEq, event] at bound
  exact bound

/-- The six-term generic hop: two Extract/HMAC pairs (decision observer and alias tester), the finite-image term and the delayed-guess term. -/
theorem core_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observed : Context × Entry → FullOutput → ProbComp Result)
    (ok : Result → Bool) (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ context output result, result ∈ support (observed context output) →
      (cands result).length ≤ qCand) :
    (privateActual source sample address observed ok cands).boolDistance
        (privateRandom sample address observed ok cands) ≤
      extractLoss hmac sample address (observer observed ok) +
        hmacLoss hmac sample address (observer observed ok) +
        extractLoss hmac sample address (tester source observed cands) +
        hmacLoss hmac sample address (tester source observed cands) +
        (2 ^ 352 : ℝ)⁻¹ + (qCand : ℝ) / (2 ^ 256 : ℝ) := by
  have triangle := (ProbComp.boolDistance_triangle
    (privateActual source sample address observed ok cands)
    (RawCtxSelectedParentSecrecy.actual source sample address (observer observed ok))
    (privateRandom sample address observed ok cands)).trans
      (add_le_add le_rfl (ProbComp.boolDistance_triangle _
        (RawCtxSelectedParentSecrecy.random sample address (observer observed ok)) _))
  have main : (RawCtxSelectedParentSecrecy.actual source sample address (observer observed ok)).boolDistance
      (RawCtxSelectedParentSecrecy.random sample address (observer observed ok)) ≤
      extractLoss hmac sample address (observer observed ok) +
        hmacLoss hmac sample address (observer observed ok) :=
    RawCtxSelectedParentSecrecy.primitive_bound source hmac correct sample address (observer observed ok)
  have real := ENNReal.toReal_mono
    (show ((2 ^ 352 : ENNReal)⁻¹ + ENNReal.ofReal (
      extractLoss hmac sample address (tester source observed cands) +
        hmacLoss hmac sample address (tester source observed cands))) ≠ ⊤ by simp)
    (RawCtxSelectedParentCandidates.real_bound source hmac correct sample address observed cands)
  have nonnegative : 0 ≤ extractLoss hmac sample address (tester source observed cands) +
      hmacLoss hmac sample address (tester source observed cands) :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal nonnegative] at real
  have uniform := ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp))
    (RawCtxSelectedParentCandidates.uniform_bound sample address observed cands qCand bounded)
  have actualSide := (actual_route source sample address observed ok cands).trans real
  have randomSide : (RawCtxSelectedParentSecrecy.random sample address (observer observed ok)).boolDistance
      (privateRandom sample address observed ok cands) ≤ (qCand : ℝ) / (2 ^ 256 : ℝ) := by
    rw [ProbComp.boolDistance_comm]
    simpa using (random_route sample address observed ok cands).trans uniform
  have inv : ((2 : ENNReal) ^ 352)⁻¹.toReal = (2 ^ 352 : ℝ)⁻¹ := by simp
  rw [inv] at actualSide
  generalize (2 ^ 352 : ℝ)⁻¹ = finite at actualSide ⊢
  generalize (qCand : ℝ) / (2 ^ 256 : ℝ) = guess at randomSide ⊢
  linarith

/-- Both observers keep the uniform-call budget of the unchanged continuation; the tester adds no sampling of its own. -/
theorem observer_queries (source : FixedHkdfSha512NoSaltSource)
    (observed : Context × Entry → FullOutput → ProbComp Result) (ok : Result → Bool)
    (cands : Result → List RootOutput) (qObserve : Nat)
    (bounded : ∀ context output, (observed context output).IsTotalQueryBound qObserve) (forTester : Bool) :
    ∀ context output,
      (reductionObserver source observed ok cands forTester context output).IsTotalQueryBound qObserve := by
  cases forTester
  · intro context output
    exact (isQueryBound_map_iff _ _ _ _ _).mpr (bounded context output)
  · exact RawCtxFullPreimageTester.tester_uniform _ _ _ bounded

/-- Both HMAC reductions make at most two challenge queries and retain every sampler, parent and observer coin; the tester makes at most `qCand` real public evaluations. -/
theorem reduction_queries (source : FixedHkdfSha512NoSaltSource) (sample : ProbComp Context)
    (address : Context → JointKdfAddress) (observed : Context × Entry → FullOutput → ProbComp Result)
    (ok : Result → Bool) (cands : Result → List RootOutput) (qSample qObserve qCand : Nat)
    (sampleBound : sample.IsTotalQueryBound qSample)
    (observeBound : ∀ context output, (observed context output).IsTotalQueryBound qObserve)
    (candidateBound : ∀ context output result, result ∈ support (observed context output) →
      (cands result).length ≤ qCand) :
    (∀ forTester, let observe := reductionObserver source observed ok cands forTester
      (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint sample address) observe).IsQueryBoundP
          IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint sample address) observe).IsQueryBoundP
          PqxdhFullSecretInputKdf.IsHmacUniformQuery ((qSample + 76) + qObserve)) ∧
      (∀ context output result, result ∈ support (observed context output) →
        (RawCtxFullPreimageTester.evaluate output (cands result)).IsTotalQueryBound qCand) :=
  ⟨fun forTester => RawCtxSelectedParentSecrecy.reduction_bounds sample address _ qSample qObserve sampleBound
      (observer_queries source observed ok cands qObserve observeBound forTester),
    RawCtxFullPreimageTester.tester_evaluation_bound _ _ candidateBound⟩

/-- Every challenger world of both reductions charges the complete sampler, the parent draw, the Extract key or random HMAC blocks, and the full observer. -/
theorem challenger_queries (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (sample : ProbComp Context) (address : Context → JointKdfAddress)
    (observed : Context × Entry → FullOutput → ProbComp Result) (ok : Result → Bool)
    (cands : Result → List RootOutput) (qSample qObserve : Nat)
    (sampleBound : sample.IsTotalQueryBound qSample)
    (observeBound : ∀ context output, (observed context output).IsTotalQueryBound qObserve)
    (forTester : Bool) :
    let observe := reductionObserver source observed ok cands forTester
    let joint := RawCtxSelectedParentSecrecy.joint sample address
    (extractRealGame hmac joint (fullExtractReduction hmac .ratchet observe)).IsTotalQueryBound
        ((qSample + 76) + qObserve) ∧
      (extractUniformGame joint (fullExtractReduction hmac .ratchet observe)).IsTotalQueryBound
        ((qSample + 76) + (64 + qObserve)) ∧
      (hmacPrfRealGame hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (64 + ((qSample + 76) + qObserve)) ∧
      (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        ((qSample + 76) + (64 + (64 + qObserve))) ∧
      (RawCtxSelectedParentSecrecy.random sample address observe).IsTotalQueryBound
        ((qSample + 76) + (76 + qObserve)) :=
  RawCtxSelectedParentSecrecy.challenger_bounds hmac sample address _ qSample qObserve sampleBound
    (observer_queries source observed ok cands qObserve observeBound forTester)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateDecision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateDecision
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateActual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateActual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateRandom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateRandom
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.observer' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.observer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.tester' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.tester
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.extractLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.extractLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.hmacLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.hmacLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reductionObserver' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reductionObserver
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.core_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.core_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.observer_queries' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.observer_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reduction_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.challenger_queries

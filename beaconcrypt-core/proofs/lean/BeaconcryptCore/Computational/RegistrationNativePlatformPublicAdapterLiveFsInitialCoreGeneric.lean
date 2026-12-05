-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore
import BeaconcryptCore.Computational.RawCtxSelectedInitialSecond

/-! Generic initializer hop on a hidden uniform root whose membership in the client's candidate list stays private. A uniform 32-byte root is drawn; in the actual game the two lineage starts are the two 32-byte halves of the production 64-byte initializer of that root (`PqxdhServerAuthKeySchedule.initializer`, the INIT-label HKDF), in the independent game they are two fresh uniform values and the root is unrelated to them. A continuation `observed` receives only the two starts. The final event is a target-free decision `decision` of the starts and the result, together with the world-side check that the hidden root is not among the continuation's candidate values `cands`; the continuation itself cannot evaluate that check.

`core_bound` bounds the distance of the two games by four terms: the Extract and HMAC-PRF advantages, at the INIT label and on a uniform 32-byte input, of the existing constructed reduction for the target-free decision distinguisher (`RootDerivationHybrid.initializer_root_hop`); the same two advantages for a separately constructed INIT preimage tester, which reruns the continuation and compares the production 76-byte INIT stream of every returned candidate with the challenge stream; the finite-image term `2^-352` of that tester; and the guessing term `qCand/2^256` for an independent uniform root in an adaptively chosen list of at most `qCand` candidates. The only premises are the functional HKDF contract `SourceFullCorrect` and the candidate-count resource bound. The resource bills of both reductions and of every challenger world are stated at the end. -/

open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhServerAuthKeySchedule (initializer uniform32)
open RegistrationNativePlatformPublicAdapterRootDerivationHybrid (initializerObserver initializerLoss)

variable {Result : Type}

/-- The production 76-byte INIT-label HKDF stream of a 32-byte root; its first 64 bytes are the initializer. -/
def initStream (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) : FullOutput :=
  productionStream source.crypto (FixedHkdfDomain.initial.address root.toList)

/-- The continuation seen through a full INIT output: it receives only the two 32-byte halves of the 64-byte prefix. -/
def continuation (observed : RootOutput → RootOutput → ProbComp Result) : Unit → FullOutput → ProbComp Result :=
  fun _ output => observed (first32 (initialPrefix output)) (RawCtxSelectedInitialSecond.secondChain (initialPrefix output))

/-- The private event: the target-free decision holds and the hidden root is not a candidate. -/
def privateDecision (decision : RootOutput → RootOutput → Result → Bool) (cands : Result → List RootOutput)
    (first second root : RootOutput) (result : Result) : Bool :=
  decision first second result && !decide (root ∈ cands result)

/-- Actual game: both starts are the halves of the production initializer of the hidden root. -/
noncomputable def actual (source : FixedHkdfSha512NoSaltSource) (observed : RootOutput → RootOutput → ProbComp Result)
    (decision : RootOutput → RootOutput → Result → Bool) (cands : Result → List RootOutput) : ProbComp Bool := do
  let root ← $ᵗ RootOutput
  privateDecision decision cands (first32 (initializer source root))
      (RawCtxSelectedInitialSecond.secondChain (initializer source root)) root <$>
    observed (first32 (initializer source root)) (RawCtxSelectedInitialSecond.secondChain (initializer source root))

/-- Independent game: the hidden root and both starts are independent uniform values. -/
noncomputable def independent (observed : RootOutput → RootOutput → ProbComp Result)
    (decision : RootOutput → RootOutput → Result → Bool) (cands : Result → List RootOutput) : ProbComp Bool := do
  let root ← $ᵗ RootOutput
  let first ← $ᵗ RootOutput
  let second ← $ᵗ RootOutput
  privateDecision decision cands first second root <$> observed first second

/-- The target-free decision distinguisher on a 64-byte initializer. -/
noncomputable def distinguisher (observed : RootOutput → RootOutput → ProbComp Result)
    (decision : RootOutput → RootOutput → Result → Bool) : HmacBlock → ProbComp Bool :=
  fun init => decision (first32 init) (RawCtxSelectedInitialSecond.secondChain init) <$>
    observed (first32 init) (RawCtxSelectedInitialSecond.secondChain init)

/-- The INIT preimage tester: it reruns the unchanged continuation on the challenge stream and accepts iff some returned candidate has exactly that production INIT stream. -/
noncomputable def tester (source : FixedHkdfSha512NoSaltSource) (observed : RootOutput → RootOutput → ProbComp Result)
    (cands : Result → List RootOutput) : FullObserver Unit :=
  RawCtxFullPreimageTester.tester (initStream source) (continuation observed) cands

/-- Extract plus HMAC-PRF advantage, at the INIT label and on a uniform 32-byte input, of the existing constructed reductions for a full-output observer. -/
noncomputable def initLoss (hmac : HmacSha512) (observe : FullObserver Unit) : ℝ :=
  (extractRealGame hmac uniform32 (fullExtractReduction hmac .initial observe)).boolDistance
      (extractUniformGame uniform32 (fullExtractReduction hmac .initial observe)) +
    (hmacPrfRealGame hmac (fullExpandReduction .initial uniform32 observe)).boolDistance
      (hmacPrfRandomGame (fullExpandReduction .initial uniform32 observe))

/-- The four-term INIT core loss: decision observer, INIT preimage tester, finite image, root guess. -/
noncomputable def coreLoss (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (observed : RootOutput → RootOutput → ProbComp Result) (decision : RootOutput → RootOutput → Result → Bool)
    (cands : Result → List RootOutput) (qCand : Nat) : ℝ :=
  initLoss hmac (initializerObserver (distinguisher observed decision)) + initLoss hmac (tester source observed cands) +
    (2 ^ 352 : ℝ)⁻¹ + (qCand : ℝ) / (2 ^ 256 : ℝ)

/-- Every INIT loss is a sum of two absolute values. -/
theorem initLoss_nonneg (hmac : HmacSha512) (observe : FullObserver Unit) : 0 ≤ initLoss hmac observe :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The 64-byte prefix of the production INIT stream is the production initializer. -/
theorem prefix_initStream {source : FixedHkdfSha512NoSaltSource} {hmac : HmacSha512}
    (correct : SourceFullCorrect source hmac) (root : RootOutput) :
    initialPrefix (initStream source root) = initializer source root := by
  rw [initStream, correct .initial, initialPrefix_expandFull, PqxdhServerAuthKeySchedule.initializer_eq correct]

/-- Dropping one conjunct changes the success mass by at most that conjunct's failure probability. -/
private theorem drop_gap {X : Type} (computation : ProbComp X) (ok bad : X → Bool) :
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


/-- Actual game: the private event and the decision distinguisher on the real initializer differ by the real root-membership event. -/
private theorem actual_route (source : FixedHkdfSha512NoSaltSource)
    (observed : RootOutput → RootOutput → ProbComp Result) (decision : RootOutput → RootOutput → Result → Bool)
    (cands : Result → List RootOutput) :
    (actual source observed decision cands).boolDistance
      (($ᵗ RootOutput) >>= fun root => distinguisher observed decision (initializer source root)) ≤
      Pr{let x ← (($ᵗ RootOutput) >>= fun root => (fun result => decide (root ∈ cands result)) <$>
        observed (first32 (initializer source root))
          (RawCtxSelectedInitialSecond.secondChain (initializer source root)))}[x = true].toReal :=
  RawCtxBadEventMixture.bind_bound ($ᵗ RootOutput) _ _ _ fun root =>
    drop_gap (observed (first32 (initializer source root))
      (RawCtxSelectedInitialSecond.secondChain (initializer source root)))
      (decision (first32 (initializer source root)) (RawCtxSelectedInitialSecond.secondChain (initializer source root)))
      (fun result => decide (root ∈ cands result))

/-- The INIT source game of the tester reruns the continuation on the production INIT stream of a uniform root. -/
private theorem tester_source (source : FixedHkdfSha512NoSaltSource) (observe : FullObserver Unit) :
    sourceFullGame source .initial uniform32 observe =
      ($ᵗ RootOutput) >>= fun root => observe () (initStream source root) := by
  simp only [sourceFullGame, uniform32, bind_assoc, pure_bind]
  rfl

/-- Real root membership makes the target-free INIT tester accept; its acceptance is bounded by the INIT advantages of the tester and the finite-image term. -/
private theorem actual_alias (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac)
    (observed : RootOutput → RootOutput → ProbComp Result) (cands : Result → List RootOutput) :
    Pr{let x ← (($ᵗ RootOutput) >>= fun root => (fun result => decide (root ∈ cands result)) <$>
        observed (first32 (initializer source root))
          (RawCtxSelectedInitialSecond.secondChain (initializer source root)))}[x = true] ≤
      (2 ^ 352 : ENNReal)⁻¹ + ENNReal.ofReal (initLoss hmac (tester source observed cands)) := by
  have hit : Pr{let x ← (($ᵗ RootOutput) >>= fun root => (fun result => decide (root ∈ cands result)) <$>
        observed (first32 (initializer source root))
          (RawCtxSelectedInitialSecond.secondChain (initializer source root)))}[x = true] ≤
      Pr{let x ← sourceFullGame source .initial uniform32 (tester source observed cands)}[x = true] := by
    rw [tester_source, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine ENNReal.tsum_le_tsum fun root => mul_le_mul' le_rfl ?_
    rw [tester, RawCtxFullPreimageTester.tester, continuation, prefix_initStream correct, prEvent_map, prEvent_map]
    exact prEvent_mono _ _ _ fun result member =>
      (RawCtxFullPreimageTester.test_iff (initStream source) (initStream source root) (cands result)).mpr
        ⟨root, by simpa using member, rfl⟩
  have comparison := ProbComp.evalDist_apply_true_le_add_ofReal_boolDistance
    (sourceFullGame source .initial uniform32 (tester source observed cands))
    (independentFullGame uniform32 (tester source observed cands))
  rw [← prEvent_eq_evalDist_singleton _ true, ← prEvent_eq_evalDist_singleton _ true] at comparison
  refine hit.trans (comparison.trans ?_)
  exact add_le_add (RawCtxFullPreimageTester.independent_test (initStream source) uniform32 (continuation observed) cands)
    (ENNReal.ofReal_le_ofReal (sourceFullAdvantage_le_extract_add_hmac source hmac correct .initial uniform32
      (tester source observed cands)))

/-- The decision hop on the initializer is the existing per-root initializer reduction. -/
private theorem observer_hop (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac)
    (observed : RootOutput → RootOutput → ProbComp Result) (decision : RootOutput → RootOutput → Result → Bool) :
    (($ᵗ RootOutput) >>= fun root => distinguisher observed decision (initializer source root)).boolDistance
      (($ᵗ HmacBlock) >>= distinguisher observed decision) ≤
      initLoss hmac (initializerObserver (distinguisher observed decision)) := by
  have hop := RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializer_root_hop source hmac correct
    (distinguisher observed decision)
  rw [bind_map_left] at hop
  exact (ENNReal.ofReal_le_ofReal_iff (initLoss_nonneg hmac _)).mp hop

/-- A uniform initializer splits into two independent uniform starts. -/
private theorem uniform_halves (observed : RootOutput → RootOutput → ProbComp Result)
    (decision : RootOutput → RootOutput → Result → Bool) :
    𝒟[($ᵗ HmacBlock) >>= distinguisher observed decision] =
      𝒟[do let first ← $ᵗ RootOutput
           let second ← $ᵗ RootOutput
           decision first second <$> observed first second] :=
  (RawCtxSelectedInitialSecond.second_observed fun first second =>
    decision first second <$> observed first second).evalDist_eq

/-- Independent game: an independent uniform root is a member of at most `qCand` adaptive candidates with probability at most `qCand/2^256`. -/
private theorem random_route (observed : RootOutput → RootOutput → ProbComp Result)
    (decision : RootOutput → RootOutput → Result → Bool) (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ first second result, result ∈ support (observed first second) → (cands result).length ≤ qCand) :
    (do let first ← $ᵗ RootOutput
        let second ← $ᵗ RootOutput
        decision first second <$> observed first second).boolDistance (independent observed decision cands) ≤
      (qCand : ℝ) / (2 ^ 256 : ℝ) := by
  let sample : ProbComp (RootOutput × RootOutput × RootOutput) := do
    let root ← $ᵗ RootOutput
    let first ← $ᵗ RootOutput
    let second ← $ᵗ RootOutput
    pure (root, first, second)
  let work : ProbComp Result := do
    let first ← $ᵗ RootOutput
    let second ← $ᵗ RootOutput
    observed first second
  have bound := RawCtxBadEventMixture.bind_bound sample
    (fun triple => privateDecision decision cands triple.2.1 triple.2.2 triple.1 <$> observed triple.2.1 triple.2.2)
    (fun triple => decision triple.2.1 triple.2.2 <$> observed triple.2.1 triple.2.2)
    (fun triple => (fun result => decide (triple.1 ∈ cands result)) <$> observed triple.2.1 triple.2.2)
    (fun triple => drop_gap (observed triple.2.1 triple.2.2) (decision triple.2.1 triple.2.2)
      (fun result => decide (triple.1 ∈ cands result)))
  have leftEq : (sample >>= fun triple =>
      privateDecision decision cands triple.2.1 triple.2.2 triple.1 <$> observed triple.2.1 triple.2.2) =
      independent observed decision cands := by
    simp only [sample, independent, bind_assoc, pure_bind]
  have rightEq : 𝒟[sample >>= fun triple => decision triple.2.1 triple.2.2 <$> observed triple.2.1 triple.2.2] =
      𝒟[do let first ← $ᵗ RootOutput
           let second ← $ᵗ RootOutput
           decision first second <$> observed first second] := by
    apply EvalDistEq.evalDist_eq
    have dropped : (sample >>= fun triple => decision triple.2.1 triple.2.2 <$> observed triple.2.1 triple.2.2) =
        (do let _ ← $ᵗ RootOutput
            let first ← $ᵗ RootOutput
            let second ← $ᵗ RootOutput
            decision first second <$> observed first second) := by
      simp only [sample, bind_assoc, pure_bind]
    rw [dropped]
    exact OracleComp.EvalDistEq.bind_const _ _
  have badEq : 𝒟[sample >>= fun triple =>
      (fun result => decide (triple.1 ∈ cands result)) <$> observed triple.2.1 triple.2.2] =
      𝒟[work >>= fun result => ($ᵗ RootOutput) >>= fun root => pure (decide (root ∈ cands result))] := by
    have shape : (sample >>= fun triple =>
        (fun result => decide (triple.1 ∈ cands result)) <$> observed triple.2.1 triple.2.2) =
        (($ᵗ RootOutput) >>= fun root => work >>= fun result => pure (decide (root ∈ cands result))) := by
      simp only [sample, work, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    rw [shape]
    exact (PqxdhSecretInputKdf.evalSPMF_sample_comm ($ᵗ RootOutput) work
      (fun root result => pure (decide (root ∈ cands result)))).evalDist_eq
  have badBound : Pr{let x ← (sample >>= fun triple =>
      (fun result => decide (triple.1 ∈ cands result)) <$> observed triple.2.1 triple.2.2)}[x = true] ≤
      (qCand : ENNReal) / (2 ^ 256 : ENNReal) := by
    rw [prEvent_eq_evalDist_singleton, badEq, ← prEvent_eq_evalDist_singleton]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ (fun result supported => ?_)
    have member : (cands result).length ≤ qCand := by
      simp only [work, mem_support_bind_iff] at supported
      obtain ⟨first, -, second, -, observedResult⟩ := supported
      exact bounded first second result observedResult
    rw [bind_pure_comp, prEvent_map]
    refine le_trans (le_of_eq ?_) ((RawCtxSelectedInputCandidates.uniform_candidates (cands result)).trans
      (ENNReal.div_le_div_right (by exact_mod_cast member) _))
    exact prEvent_congr _ _ _ fun root => by simp only [decide_eq_true_eq]
  rw [leftEq] at bound
  have realBad := ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) badBound
  rw [ENNReal.toReal_div] at realBad
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at realBad
  rw [ProbComp.boolDistance_comm]
  have same : (independent observed decision cands).boolDistance
      (do let first ← $ᵗ RootOutput
          let second ← $ᵗ RootOutput
          decision first second <$> observed first second) =
      (independent observed decision cands).boolDistance
        (sample >>= fun triple => decision triple.2.1 triple.2.2 <$> observed triple.2.1 triple.2.2) := by
    simp only [ProbComp.boolDistance, rightEq]
  rw [same]
  exact bound.trans realBad

/-- The four-term INIT core: the actual initializer world and the independent-start world differ by at most the INIT advantages of the decision observer and of the INIT preimage tester, the finite-image term and the independent-root guessing term. -/
theorem core_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (observed : RootOutput → RootOutput → ProbComp Result)
    (decision : RootOutput → RootOutput → Result → Bool) (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ first second result, result ∈ support (observed first second) → (cands result).length ≤ qCand) :
    (actual source observed decision cands).boolDistance (independent observed decision cands) ≤
      coreLoss source hmac observed decision cands qCand := by
  have actualSide := actual_route source observed decision cands
  have aliasBound := ENNReal.toReal_mono
    (show ((2 ^ 352 : ENNReal)⁻¹ + ENNReal.ofReal (initLoss hmac (tester source observed cands))) ≠ ⊤ by simp)
    (actual_alias source hmac correct observed cands)
  rw [ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (initLoss_nonneg hmac _)] at aliasBound
  have inv : ((2 : ENNReal) ^ 352)⁻¹.toReal = (2 ^ 352 : ℝ)⁻¹ := by simp
  rw [inv] at aliasBound
  have hop := observer_hop source hmac correct observed decision
  have randomSide := random_route observed decision cands qCand bounded
  have same : (($ᵗ HmacBlock) >>= distinguisher observed decision).boolDistance (independent observed decision cands) =
      (do let first ← $ᵗ RootOutput
          let second ← $ᵗ RootOutput
          decision first second <$> observed first second).boolDistance (independent observed decision cands) := by
    simp only [ProbComp.boolDistance, uniform_halves]
  rw [← same] at randomSide
  have triangle := (ProbComp.boolDistance_triangle (actual source observed decision cands)
    (($ᵗ RootOutput) >>= fun root => distinguisher observed decision (initializer source root))
    (independent observed decision cands)).trans
      (add_le_add le_rfl (ProbComp.boolDistance_triangle _ (($ᵗ HmacBlock) >>= distinguisher observed decision) _))
  unfold coreLoss
  generalize (2 ^ 352 : ℝ)⁻¹ = finite at aliasBound ⊢
  generalize (qCand : ℝ) / (2 ^ 256 : ℝ) = guess at randomSide ⊢
  linarith

/-- Selects the decision observer (`false`) or the INIT preimage tester (`true`) for the shared resource bills. -/
noncomputable def reductionObserver (source : FixedHkdfSha512NoSaltSource)
    (observed : RootOutput → RootOutput → ProbComp Result) (decision : RootOutput → RootOutput → Result → Bool)
    (cands : Result → List RootOutput) (forTester : Bool) : FullObserver Unit :=
  if forTester then tester source observed cands else initializerObserver (distinguisher observed decision)

/-- The uniform 32-byte root sampler makes exactly its 32 byte draws. -/
private theorem uniform32_queries : uniform32.IsTotalQueryBound 32 := by
  simpa only [uniform32, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32

/-- Both observers keep the uniform-call budget of the unchanged continuation; the tester adds no sampling of its own. -/
theorem observer_queries (source : FixedHkdfSha512NoSaltSource)
    (observed : RootOutput → RootOutput → ProbComp Result) (decision : RootOutput → RootOutput → Result → Bool)
    (cands : Result → List RootOutput) (qObserve : Nat)
    (bounded : ∀ first second, (observed first second).IsTotalQueryBound qObserve) (forTester : Bool) :
    ∀ context output, (reductionObserver source observed decision cands forTester context output).IsTotalQueryBound
      qObserve := by
  cases forTester
  · intro context output
    exact (isQueryBound_map_iff _ _ _ _ _).mpr (bounded _ _)
  · exact RawCtxFullPreimageTester.tester_uniform _ _ _ fun _ _ => bounded _ _

/-- Both HMAC reductions make at most two challenge queries and retain the 32 root draws and every continuation coin; the tester makes at most `qCand` real INIT evaluations. -/
theorem reduction_queries (source : FixedHkdfSha512NoSaltSource)
    (observed : RootOutput → RootOutput → ProbComp Result) (decision : RootOutput → RootOutput → Result → Bool)
    (cands : Result → List RootOutput) (qObserve qCand : Nat)
    (observeBound : ∀ first second, (observed first second).IsTotalQueryBound qObserve)
    (candidateBound : ∀ first second result, result ∈ support (observed first second) →
      (cands result).length ≤ qCand) :
    (∀ forTester, let observe := reductionObserver source observed decision cands forTester
      (fullExpandReduction .initial uniform32 observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .initial uniform32 observe).IsQueryBoundP
          PqxdhFullSecretInputKdf.IsHmacUniformQuery (32 + qObserve)) ∧
      (∀ context output result, result ∈ support (continuation observed context output) →
        (RawCtxFullPreimageTester.evaluate output (cands result)).IsTotalQueryBound qCand) :=
  ⟨fun forTester => ⟨fullExpandReduction_hmac_query_bound _ _ _,
      fullExpandReduction_uniform_query_bound _ _ _ uniform32_queries
        (observer_queries source observed decision cands qObserve observeBound forTester)⟩,
    RawCtxFullPreimageTester.tester_evaluation_bound _ _ fun _ _ result supported =>
      candidateBound _ _ result supported⟩

/-- Every challenger world of both reductions charges the 32 root draws, the Extract key or random HMAC blocks where used, and the full continuation. -/
theorem challenger_queries (hmac : HmacSha512) (source : FixedHkdfSha512NoSaltSource)
    (observed : RootOutput → RootOutput → ProbComp Result) (decision : RootOutput → RootOutput → Result → Bool)
    (cands : Result → List RootOutput) (qObserve : Nat)
    (observeBound : ∀ first second, (observed first second).IsTotalQueryBound qObserve) (forTester : Bool) :
    let observe := reductionObserver source observed decision cands forTester
    (extractRealGame hmac uniform32 (fullExtractReduction hmac .initial observe)).IsTotalQueryBound (32 + qObserve) ∧
      (extractUniformGame uniform32 (fullExtractReduction hmac .initial observe)).IsTotalQueryBound
        (32 + (64 + qObserve)) ∧
      (hmacPrfRealGame hmac (fullExpandReduction .initial uniform32 observe)).IsTotalQueryBound
        (64 + (32 + qObserve)) ∧
      (hmacPrfRandomGame (fullExpandReduction .initial uniform32 observe)).IsTotalQueryBound
        (32 + (64 + (64 + qObserve))) ∧
      (independentFullGame uniform32 observe).IsTotalQueryBound (32 + (76 + qObserve)) := by
  have observer := observer_queries source observed decision cands qObserve observeBound forTester
  refine ⟨?_, fullExtractUniform_uniform_query_bound hmac .initial _ _ uniform32_queries observer,
    fullHmacReal_uniform_query_bound hmac .initial _ _ uniform32_queries observer,
    fullHmacRandom_uniform_query_bound .initial _ _ uniform32_queries observer,
    independentFullGame_uniform_query_bound _ _ uniform32_queries observer⟩
  exact isTotalQueryBound_bind uniform32_queries (fun pair => observer pair.1 _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initStream' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initStream

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.continuation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.privateDecision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.privateDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.independent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.distinguisher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.distinguisher

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.tester' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.tester

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.coreLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.coreLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initLoss_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initLoss_nonneg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.prefix_initStream' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.prefix_initStream

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.core_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.core_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reductionObserver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reductionObserver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.observer_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.observer_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reduction_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.challenger_queries

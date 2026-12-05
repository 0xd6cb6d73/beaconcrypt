-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRegistrationJointKemSecondEntry

/-!
# Generic root-table derivation hybrid

This module is source-free. It concerns a client of coins and of value requests at 128-byte root coordinates (`PqxdhCorrelatedExtractFamily.Message`), whose fresh coordinates are answered, in first-touch order, by a value derived from a fresh uniform 32-byte root by a fixed public function `derive : RootOutput → Out`. Repeated coordinates are answered from the table.

The hybrid `hybrid derive client count` answers the first `count` fresh coordinates with uniform values of `Out` and every later fresh coordinate with `derive` of a fresh uniform root, so `hybrid derive client 0` is the real game `real derive client` in which every entry is derived. The `index`-th hop draws the `index`-th fresh value eagerly (`PqxdhRegistrationJointKemSecondEntry.indexed_eager_output`), so hybrids `index` and `index + 1` are the derived and the uniform world of the single-value distinguisher `reduction derive client index`. Any per-root hop bound `perLoss` for the derivation therefore telescopes, and a client with at most `count` value requests sees only the first `count` samplers, so `hybrid derive client count` is VCVio's lazy uniform table (`all_uniform`). The main theorem `bound_of_hop` bounds the real game against the uniform table by the sum of `perLoss` over the `count` explicitly constructed reductions.

Three instantiations discharge the per-root hop with existing reductions and no new assumption:

- `keySchedule_bound`: `derive := PqxdhServerAuthKeySchedule.fromRoot source` (the 108-byte key schedule from a root) and the four key-schedule advantages `PqxdhRegistrationJointKemSecondEntry.keyScheduleBound` (two Extract advantages on a uniform 32-byte input and two HMAC-SHA-512 PRF advantages), by `keySchedule_hop`. `keySchedule_bound_real` restates it with real-valued sums, which is the statement of the generic root-level key hybrid of the archival plan.
- `initializer_bound`: `derive := PqxdhServerAuthKeySchedule.initializer source` (the 64-byte production initial ratchet HKDF of a root) and the Extract-uniform and HMAC-PRF advantages of `PqxdhFullSecretInputKdf.sourceFullAdvantage_le_extract_add_hmac` at the initial label, on an observer that keeps the first 64-byte block of the full expansion.
- `step_bound`: `derive := PqxdhServerAuthKeySchedule.step source` (the full 76-byte production message step of a root) and the same two advantages on the observer that forwards the whole output.

All three use only the functional contract `SourceFullCorrect` and the value-request bound. Every reduction is built from the client; no premise of the three instantiations is quantified over adversaries, and the only inequalities are triangle inequalities.
-/

open OracleComp OracleSpec ENNReal

set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid

open PqxdhRegistrationJointKemSecondEntry (indexedImpl indexed_eager_output indexed_lazy pin pin_congr IsValue
  lazyImpl keyScheduleBound keySchedule_hop)
open PqxdhSecretInputKdf (RootOutput HmacBlock HmacSha512 hmacPrfRealGame hmacPrfRandomGame extractRealGame
  extractUniformGame)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource FixedHkdfDomain)
open PqxdhFullSecretInputKdf (SourceFullCorrect FullOutput FullObserver fullExtractReduction fullExpandReduction
  initialPrefix)
open PqxdhServerAuthKeySchedule (fromRoot initializer uniform32)

/-- A client of coins and of value requests at 128-byte root coordinates answered in `Out`. -/
abbrev Spec (Out : Type) := PqxdhRegistrationJointKemSecondEntry.Spec PqxdhCorrelatedExtractFamily.Message Out

section Generic

variable {Out : Type} [SampleableType Out]

/-- The sampler of the `count`-th hybrid: the first `count` fresh coordinates get uniform values, every later one the derivation of a fresh uniform root. -/
noncomputable def sampler (derive : RootOutput → Out) (count : ℕ) : ℕ → ProbComp Out := fun index =>
  if index < count then $ᵗ Out else derive <$> ($ᵗ RootOutput)

/-- The `count`-th hybrid on the indexed lazy table, started empty. -/
noncomputable def hybrid (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool) (count : ℕ) :
    ProbComp Bool :=
  (simulateQ (indexedImpl (sampler derive count)) client).run' (∅, 0)

/-- The single-value distinguisher of the `index`-th fresh coordinate: the `index`-th hybrid with that coordinate answered by the given value. -/
noncomputable def reduction (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool) (index : ℕ) :
    Out → ProbComp Bool := fun value =>
  (simulateQ (indexedImpl (pin index value (sampler derive index))) client).run' (∅, 0)

/-- The ideal game: VCVio's lazy uniform table on the coordinates. -/
noncomputable def uniform (client : OracleComp (Spec Out) Bool) : ProbComp Bool :=
  (simulateQ lazyImpl client).run' ∅

/-- The real game: every fresh coordinate is answered by the derivation of a fresh uniform root. -/
noncomputable def real (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool) : ProbComp Bool :=
  (simulateQ (indexedImpl fun _ => derive <$> ($ᵗ RootOutput)) client).run' (∅, 0)

/-- The `0`-th hybrid is the real game: no coordinate is uniform yet. -/
theorem hybrid_zero (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool) :
    hybrid derive client 0 = real derive client := by
  have constant : sampler derive 0 = fun _ => derive <$> ($ᵗ RootOutput) := by
    funext index
    simp [sampler]
  rw [hybrid, real, constant]

/-- The `index`-th hybrid is the derived world of the `index`-th reduction. -/
theorem hybrid_derived (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool) (index : ℕ) :
    𝒟[hybrid derive client index] = 𝒟[(derive <$> ($ᵗ RootOutput)) >>= reduction derive client index] := by
  rw [hybrid, indexed_eager_output (sampler derive index) index client (∅, 0)]
  have at_index : sampler derive index index = derive <$> ($ᵗ RootOutput) := by
    simp [sampler]
  rw [at_index]
  rfl

/-- The `index + 1`-st hybrid is the uniform world of the `index`-th reduction. -/
theorem hybrid_uniform (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool) (index : ℕ) :
    𝒟[hybrid derive client (index + 1)] = 𝒟[($ᵗ Out) >>= reduction derive client index] := by
  rw [hybrid, indexed_eager_output (sampler derive (index + 1)) index client (∅, 0)]
  have pinned : ∀ value, pin index value (sampler derive (index + 1)) =
      pin index value (sampler derive index) := fun value =>
    pin_congr index value _ _ fun other different => by
      simp only [sampler]
      congr 1
      exact propext ⟨fun below => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ below) different,
        fun below => Nat.lt_succ_of_lt below⟩
  have at_index : sampler derive (index + 1) index = $ᵗ Out := by
    simp [sampler]
  simp only [at_index, pinned]
  rfl

/-- One hop: making the `index`-th fresh coordinate uniform costs the per-root hop bound of the `index`-th reduction. -/
theorem hop (derive : RootOutput → Out) (perLoss : (Out → ProbComp Bool) → ℝ≥0∞)
    (rootHop : ∀ distinguisher : Out → ProbComp Bool,
      ENNReal.ofReal (((derive <$> ($ᵗ RootOutput)) >>= distinguisher).boolDistance
        (($ᵗ Out) >>= distinguisher)) ≤ perLoss distinguisher)
    (client : OracleComp (Spec Out) Bool) (index : ℕ) :
    ENNReal.ofReal ((hybrid derive client index).boolDistance (hybrid derive client (index + 1))) ≤
      perLoss (reduction derive client index) := by
  rw [PqxdhServerAuthKeySchedule.advantage_congr (hybrid_derived derive client index)
    (hybrid_uniform derive client index)]
  exact rootHop _

/-- The hybrids telescope: from the real game to the `count`-th hybrid the advantage is at most the sum of the per-root hop bounds of the first `count` reductions. -/
theorem telescope (derive : RootOutput → Out) (perLoss : (Out → ProbComp Bool) → ℝ≥0∞)
    (rootHop : ∀ distinguisher : Out → ProbComp Bool,
      ENNReal.ofReal (((derive <$> ($ᵗ RootOutput)) >>= distinguisher).boolDistance
        (($ᵗ Out) >>= distinguisher)) ≤ perLoss distinguisher)
    (client : OracleComp (Spec Out) Bool) (count : ℕ) :
    ENNReal.ofReal ((hybrid derive client 0).boolDistance (hybrid derive client count)) ≤
      ∑ index ∈ Finset.range count, perLoss (reduction derive client index) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ]
    refine (ENNReal.ofReal_le_ofReal (ProbComp.boolDistance_triangle _ (hybrid derive client count) _)).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add ih ?_)
    exact hop derive perLoss rootHop client count

/-- A client with at most `count` value requests sees only the first `count` samplers, which are uniform, so the `count`-th hybrid is the lazy uniform table. Repeated coordinates do not consume another index. -/
theorem all_uniform (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool) (count : ℕ)
    (bounded : client.IsQueryBoundP (IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Out)) count) :
    hybrid derive client count = uniform client := by
  have lazy := indexed_lazy (sampler derive count) count
    (fun index below => by simp only [sampler, below, ite_true]) client count bounded
    ((∅ : (PqxdhCorrelatedExtractFamily.Message →ₒ Out).QueryCache), 0) (by simp)
  have final := congrArg (fun work => Prod.fst <$> work) lazy
  simpa only [hybrid, uniform, StateT.run'_eq, Functor.map_map, Prod.map, id_eq] using final

/-- The generic root-derivation bound: for a client with at most `count` value requests, the real game (every entry derived from a fresh uniform root) against the lazy uniform table is at most the sum of the per-root hop bounds of the `count` reductions built from the client. -/
theorem bound_of_hop (derive : RootOutput → Out) (perLoss : (Out → ProbComp Bool) → ℝ≥0∞)
    (rootHop : ∀ distinguisher : Out → ProbComp Bool,
      ENNReal.ofReal (((derive <$> ($ᵗ RootOutput)) >>= distinguisher).boolDistance
        (($ᵗ Out) >>= distinguisher)) ≤ perLoss distinguisher)
    (client : OracleComp (Spec Out) Bool) (count : ℕ)
    (bounded : client.IsQueryBoundP (IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Out)) count) :
    ENNReal.ofReal ((hybrid derive client 0).boolDistance (uniform client)) ≤
      ∑ index ∈ Finset.range count, perLoss (reduction derive client index) := by
  rw [← all_uniform derive client count bounded]
  exact telescope derive perLoss rootHop client count

/-- Sanity check of the empty case: a client with no value request has the same real and ideal game, and the bound's loss sum is empty. -/
theorem real_eq_uniform_of_no_value (derive : RootOutput → Out) (client : OracleComp (Spec Out) Bool)
    (bounded : client.IsQueryBoundP (IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Out)) 0) :
    real derive client = uniform client := by
  rw [← hybrid_zero, all_uniform derive client 0 bounded]

end Generic

/-! ### The key schedule from a root -/

/-- The per-root hop of the key schedule from a root, in the generic form: the four key-schedule advantages of `keyScheduleBound`. -/
theorem keySchedule_root_hop (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (distinguisher : PqxdhServerAuthKeySchedule.Distinguisher) :
    ENNReal.ofReal (((fromRoot source <$> ($ᵗ RootOutput)) >>= distinguisher).boolDistance
        (($ᵗ PqxdhServerAuthKeySchedule.Output) >>= distinguisher)) ≤
      ENNReal.ofReal (keyScheduleBound source hmac distinguisher) := by
  have derived : (fromRoot source <$> ($ᵗ RootOutput)) >>= distinguisher =
      PqxdhServerAuthKeySchedule.rootHybrid source distinguisher := by
    rw [bind_map_left]
    rfl
  rw [derived]
  exact ENNReal.ofReal_le_ofReal (keySchedule_hop source hmac correct distinguisher)

/-- The root-derivation bound for the 108-byte key schedule from a root: the real game against the lazy uniform table costs the four key-schedule advantages of each of the `count` reductions. -/
theorem keySchedule_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (client : OracleComp (Spec PqxdhServerAuthKeySchedule.Output) Bool)
    (count : ℕ)
    (bounded : client.IsQueryBoundP
      (IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := PqxdhServerAuthKeySchedule.Output)) count) :
    ENNReal.ofReal ((hybrid (fromRoot source) client 0).boolDistance (uniform client)) ≤
      ∑ index ∈ Finset.range count,
        ENNReal.ofReal (keyScheduleBound source hmac (reduction (fromRoot source) client index)) :=
  bound_of_hop (fromRoot source) (fun distinguisher => ENNReal.ofReal (keyScheduleBound source hmac distinguisher))
    (keySchedule_root_hop source hmac correct) client count bounded

/-- The key-schedule bound is a sum of advantages, hence nonnegative. -/
theorem keyScheduleBound_nonneg (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (distinguisher : PqxdhServerAuthKeySchedule.Distinguisher) :
    0 ≤ keyScheduleBound source hmac distinguisher := by
  unfold keyScheduleBound ProbComp.boolDistance
  positivity

/-- `keySchedule_bound` with real-valued advantages and sums. -/
theorem keySchedule_bound_real (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (client : OracleComp (Spec PqxdhServerAuthKeySchedule.Output) Bool)
    (count : ℕ)
    (bounded : client.IsQueryBoundP
      (IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := PqxdhServerAuthKeySchedule.Output)) count) :
    (hybrid (fromRoot source) client 0).boolDistance (uniform client) ≤
      ∑ index ∈ Finset.range count, keyScheduleBound source hmac (reduction (fromRoot source) client index) := by
  have bound := keySchedule_bound source hmac correct client count bounded
  rw [← ENNReal.ofReal_sum_of_nonneg fun index _ => keyScheduleBound_nonneg source hmac _] at bound
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun index _ => keyScheduleBound_nonneg source hmac _)).1 bound

/-! ### The production initial ratchet HKDF of a root -/

/-- The full-expansion observer of a 64-byte initializer distinguisher: it keeps the first 64-byte block of the 76-byte output. -/
def initializerObserver (distinguisher : HmacBlock → ProbComp Bool) : FullObserver Unit :=
  fun _ output => distinguisher (initialPrefix output)

/-- The per-root loss of the initializer: the Extract-uniform advantage on a uniform 32-byte input and the HMAC-SHA-512 PRF advantage of the full-expansion reduction at the initial label, both on the observer `initializerObserver distinguisher`. -/
noncomputable def initializerLoss (hmac : HmacSha512) (distinguisher : HmacBlock → ProbComp Bool) : ℝ :=
  (extractRealGame hmac uniform32
      (fullExtractReduction hmac .initial (initializerObserver distinguisher))).boolDistance
    (extractUniformGame uniform32 (fullExtractReduction hmac .initial (initializerObserver distinguisher))) +
  (hmacPrfRealGame hmac (fullExpandReduction .initial uniform32 (initializerObserver distinguisher))).boolDistance
    (hmacPrfRandomGame (fullExpandReduction .initial uniform32 (initializerObserver distinguisher)))

/-- The source full game at the initial label on the uniform root sampler is the derived initializer world. -/
private theorem initializer_source (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (distinguisher : HmacBlock → ProbComp Bool) :
    PqxdhFullSecretInputKdf.sourceFullGame source .initial uniform32 (initializerObserver distinguisher) =
      (initializer source <$> ($ᵗ RootOutput)) >>= distinguisher := by
  have prefixed : ∀ root : RootOutput, initialPrefix (PqxdhJointKdf.productionStream source.crypto
      (FixedHkdfDomain.initial.address root.toList)) = initializer source root := fun root => by
    rw [correct .initial, PqxdhFullSecretInputKdf.initialPrefix_expandFull,
      PqxdhServerAuthKeySchedule.initializer_eq correct]
  simp only [PqxdhFullSecretInputKdf.sourceFullGame, uniform32, initializerObserver, bind_assoc, pure_bind,
    bind_map_left, prefixed]

/-- The independent full game on the uniform root sampler has the distribution of the uniform initializer world. -/
private theorem initializer_independent (distinguisher : HmacBlock → ProbComp Bool) :
    𝒟[PqxdhFullSecretInputKdf.independentFullGame uniform32 (initializerObserver distinguisher)] =
      𝒟[($ᵗ HmacBlock) >>= distinguisher] := by
  apply EvalDistEq.evalDist_eq
  have dropped : PqxdhFullSecretInputKdf.independentFullGame uniform32 (initializerObserver distinguisher) =
      (do let _ ← ($ᵗ RootOutput); (initialPrefix <$> ($ᵗ FullOutput)) >>= distinguisher) := by
    simp only [PqxdhFullSecretInputKdf.independentFullGame, uniform32, initializerObserver, bind_assoc, pure_bind,
      bind_map_left]
  rw [dropped]
  exact (OracleComp.EvalDistEq.bind_const _ _).trans
    (PqxdhFullSecretInputKdf.initialPrefix_uniform.bind_left distinguisher)

/-- The per-root hop of the production initial ratchet HKDF: a derived initializer against 64 uniform bytes costs the Extract-uniform and HMAC-PRF advantages of `sourceFullAdvantage_le_extract_add_hmac`. -/
theorem initializer_root_hop (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (distinguisher : HmacBlock → ProbComp Bool) :
    ENNReal.ofReal (((initializer source <$> ($ᵗ RootOutput)) >>= distinguisher).boolDistance
        (($ᵗ HmacBlock) >>= distinguisher)) ≤
      ENNReal.ofReal (initializerLoss hmac distinguisher) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have same := PqxdhServerAuthKeySchedule.advantage_congr
    (congrArg (fun game => 𝒟[game]) (initializer_source source hmac correct distinguisher))
    (initializer_independent distinguisher)
  rw [← same]
  exact PqxdhFullSecretInputKdf.sourceFullAdvantage_le_extract_add_hmac source hmac correct .initial uniform32
    (initializerObserver distinguisher)

/-- The root-derivation bound for the production initial ratchet HKDF of a root: the real game against the lazy uniform 64-byte table costs the Extract-uniform and HMAC-PRF advantages of each of the `count` reductions. -/
theorem initializer_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (client : OracleComp (Spec HmacBlock) Bool) (count : ℕ)
    (bounded : client.IsQueryBoundP (IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := HmacBlock)) count) :
    ENNReal.ofReal ((hybrid (initializer source) client 0).boolDistance (uniform client)) ≤
      ∑ index ∈ Finset.range count,
        ENNReal.ofReal (initializerLoss hmac (reduction (initializer source) client index)) :=
  bound_of_hop (initializer source) (fun distinguisher => ENNReal.ofReal (initializerLoss hmac distinguisher))
    (initializer_root_hop source hmac correct) client count bounded

/-! ### The full production ratchet step of a root -/

/-- The per-root loss of the full 76-byte ratchet step: the two advantages of `sourceFullAdvantage_le_extract_add_hmac` at the ratchet label on the uniform root sampler and the observer that forwards the output. -/
noncomputable def stepLoss (hmac : HmacSha512) (distinguisher : FullOutput → ProbComp Bool) : ℝ :=
  (extractRealGame hmac uniform32 (fullExtractReduction hmac .ratchet fun _ => distinguisher)).boolDistance
    (extractUniformGame uniform32 (fullExtractReduction hmac .ratchet fun _ => distinguisher)) +
  (hmacPrfRealGame hmac (fullExpandReduction .ratchet uniform32 fun _ => distinguisher)).boolDistance
    (hmacPrfRandomGame (fullExpandReduction .ratchet uniform32 fun _ => distinguisher))

/-- The per-root hop of the full production ratchet step `HKDF(root, INFO_R, 76)` against 76 uniform bytes. -/
theorem step_root_hop (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (distinguisher : FullOutput → ProbComp Bool) :
    ENNReal.ofReal (((PqxdhServerAuthKeySchedule.step source <$> ($ᵗ RootOutput)) >>= distinguisher).boolDistance
        (($ᵗ FullOutput) >>= distinguisher)) ≤
      ENNReal.ofReal (stepLoss hmac distinguisher) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have real : PqxdhFullSecretInputKdf.sourceFullGame source .ratchet uniform32 (fun _ => distinguisher) =
      (PqxdhServerAuthKeySchedule.step source <$> ($ᵗ RootOutput)) >>= distinguisher := by
    simp only [PqxdhFullSecretInputKdf.sourceFullGame, uniform32, bind_assoc, pure_bind, bind_map_left]
    rfl
  have ideal : 𝒟[PqxdhFullSecretInputKdf.independentFullGame uniform32 (fun _ => distinguisher)] =
      𝒟[($ᵗ FullOutput) >>= distinguisher] := by
    apply EvalDistEq.evalDist_eq
    simp only [PqxdhFullSecretInputKdf.independentFullGame, uniform32, bind_assoc, pure_bind]
    exact OracleComp.EvalDistEq.bind_const _ _
  rw [← PqxdhServerAuthKeySchedule.advantage_congr (congrArg (fun game => 𝒟[game]) real) ideal]
  exact PqxdhFullSecretInputKdf.sourceFullAdvantage_le_extract_add_hmac source hmac correct .ratchet uniform32
    fun _ => distinguisher

/-- The root-derivation bound for the full production ratchet step of a root: the real game against the lazy uniform 76-byte table costs the two advantages of `stepLoss` for each of the `count` reductions. -/
theorem step_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (client : OracleComp (Spec FullOutput) Bool) (count : ℕ)
    (bounded : client.IsQueryBoundP (IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := FullOutput)) count) :
    ENNReal.ofReal ((hybrid (PqxdhServerAuthKeySchedule.step source) client 0).boolDistance (uniform client)) ≤
      ∑ index ∈ Finset.range count,
        ENNReal.ofReal (stepLoss hmac (reduction (PqxdhServerAuthKeySchedule.step source) client index)) :=
  bound_of_hop (PqxdhServerAuthKeySchedule.step source)
    (fun distinguisher => ENNReal.ofReal (stepLoss hmac distinguisher)) (step_root_hop source hmac correct) client
    count bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.Spec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.Spec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.sampler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.sampler
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.reduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid_derived
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid_uniform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.telescope
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.all_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.all_uniform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.bound_of_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.bound_of_hop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.real_eq_uniform_of_no_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.real_eq_uniform_of_no_value
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_root_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_root_hop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keyScheduleBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keyScheduleBound_nonneg
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_bound_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_bound_real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializerObserver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializerObserver
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializerLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializerLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializer_root_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializer_root_hop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializer_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.initializer_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.stepLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.stepLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.step_root_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.step_root_hop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.step_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid.step_bound

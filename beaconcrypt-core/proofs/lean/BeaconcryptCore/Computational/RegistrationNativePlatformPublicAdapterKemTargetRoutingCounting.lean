-- SPDX-License-Identifier: 0BSD
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.ProbComp.Basic
/-! Generic counting instrumentation for the KEM-first routing proof. `counted p impl` runs the stateful implementation `impl` unchanged and additionally counts, in a separate natural-number coordinate, the queries that satisfy `p`. Erasing the counter gives back exactly the original run (`counted_project`), so every supported counted run projects to a supported original run (`counted_support`). A syntactic query bound of the simulated program bounds the counter on every supported run (`counted_bound`). Finally, `run_invariant` lifts a per-query invariant together with a reflexive and transitive state relation from single queries to arbitrary adaptive programs. These lemmas contain no cryptographic content; they let the routing proof count challenge-channel queries on the actual real execution. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting
variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-- Run `impl` unchanged and count the queries satisfying `p` in an extra coordinate. -/
def counted (p : ι → Prop) [DecidablePred p] (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (σ × Nat) ProbComp) := fun query before =>
  (fun result => (result.1, (result.2, before.2 + if p query then 1 else 0))) <$> (impl query).run before.1

/-- Erasing the counter gives exactly the original run, for every program and every initial state. -/
theorem counted_project (p : ι → Prop) [DecidablePred p] (impl : QueryImpl spec (StateT σ ProbComp))
    (work : OracleComp spec α) (before : σ × Nat) :
    Prod.map id Prod.fst <$> (simulateQ (counted p impl) work).run before = (simulateQ impl work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun query current => by
    simp only [counted, StateT.run, Functor.map_map, Prod.map, id_eq]
    exact id_map _) work before

/-- Every supported counted run projects to a supported original run. -/
theorem counted_support (p : ι → Prop) [DecidablePred p] (impl : QueryImpl spec (StateT σ ProbComp))
    (work : OracleComp spec α) (before : σ × Nat) (result : α × (σ × Nat))
    (supported : result ∈ support ((simulateQ (counted p impl) work).run before)) :
    (result.1, result.2.1) ∈ support ((simulateQ impl work).run before.1) := by
  rw [← counted_project p impl work before, support_map]
  exact ⟨result, supported, rfl⟩

/-- A syntactic bound on the `p`-queries of a program bounds the counter increase on every supported counted run. -/
theorem counted_bound (p : ι → Prop) [DecidablePred p] (impl : QueryImpl spec (StateT σ ProbComp))
    (work : OracleComp spec α) (cap : Nat) (bounded : work.IsQueryBoundP p cap) (before : σ × Nat)
    (result : α × (σ × Nat)) (supported : result ∈ support ((simulateQ (counted p impl) work).run before)) :
    result.2.2 ≤ before.2 + cap := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (impl := counted p impl) Prod.snd ?_ ?_ bounded before result supported
  · intro query hit current outcome reached
    simp only [counted, StateT.run, support_map, Set.mem_image] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    simp [hit]
  · intro query miss current outcome reached
    simp only [counted, StateT.run, support_map, Set.mem_image] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    simp [miss]

/-- A per-query invariant and a reflexive, transitive state relation lift to every adaptive program. -/
theorem run_invariant (impl : QueryImpl spec (StateT σ ProbComp)) (holds : σ → Prop) (related : σ → σ → Prop)
    (refl : ∀ state, related state state) (trans : ∀ first second third, related first second → related second third → related first third)
    (step : ∀ query before, holds before → ∀ result ∈ support ((impl query).run before), holds result.2 ∧ related before result.2)
    (work : OracleComp spec α) (before : σ) (initial : holds before) :
    ∀ result ∈ support ((simulateQ impl work).run before), holds result.2 ∧ related before result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    intro result reached
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact ⟨initial, refl before⟩
  | query_bind query next ih =>
    intro result reached
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, first, rest⟩ := reached
    have head := step query before initial middle first
    have tail := ih middle.1 middle.2 head.1 result rest
    exact ⟨tail.1, trans _ _ _ head.2 tail.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_project' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_support' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.counted_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.run_invariant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting.run_invariant

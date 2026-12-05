-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting
/-! Two generic lemmas for the KEM-first routing proof, without cryptographic content. `scoped_invariant` lifts a per-query invariant of a stateful implementation to every program whose queries all satisfy a scope predicate (for example the representability scope of the actual native client, `LedgerScope.as_mode`). `counted_mono` compares two counting instrumentations (`KemTargetRoutingCounting.counted`) of the same implementation: every supported run that counts a smaller query class has a supported run counting a larger class with the same output and state and at least the same increase, so a zero bound for the larger class bounds the smaller one. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped
open RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting (counted)

/-- A per-query invariant lifts to every program whose queries all satisfy a scope predicate. -/
theorem scoped_invariant {ι σ α : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT σ ProbComp)) (allowed : ι → Prop)
    (holds : σ → Prop) (step : ∀ query, allowed query → ∀ before, holds before → ∀ result ∈ support ((impl query).run before), holds result.2)
    (work : OracleComp spec α) (scope : work.AllQueriesSatisfy allowed) (before : σ) (initial : holds before) :
    ∀ result ∈ support ((simulateQ impl work).run before), holds result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    intro result reached
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact initial
  | query_bind query next ih =>
    intro result reached
    rw [allQueriesSatisfy_query_bind_iff] at scope
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, first, rest⟩ := reached
    exact ih middle.1 (scope.2 middle.1) middle.2 (step query scope.1 before initial middle first) result rest

/-- Counting a smaller query class never counts more: every supported run counting `p` has a supported run counting the larger class `q` with the same output and state and at least the same increase. -/
theorem counted_mono {ι σ α : Type} {spec : OracleSpec ι} (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (implies : ∀ query, p query → q query) (impl : QueryImpl spec (StateT σ ProbComp)) (work : OracleComp spec α) :
    ∀ (before : σ) (start other : Nat) (result : α × (σ × Nat)),
      result ∈ support ((simulateQ (counted p impl) work).run (before, start)) →
      ∃ total, (result.1, (result.2.1, total)) ∈ support ((simulateQ (counted q impl) work).run (before, other)) ∧
        result.2.2 + other ≤ total + start := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    intro before start other result reached
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact ⟨other, by simp, by simp only; omega⟩
  | query_bind query next ih =>
    intro before start other result reached
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at reached ⊢
    obtain ⟨middle, first, rest⟩ := reached
    simp only [counted, StateT.run, support_map, Set.mem_image] at first
    obtain ⟨inner, innerReached, rfl⟩ := first
    obtain ⟨total, tail, bound⟩ := ih inner.1 inner.2 _ (other + if q query then 1 else 0) result rest
    refine ⟨total, ⟨(inner.1, (inner.2, other + if q query then 1 else 0)), ?_, tail⟩, ?_⟩
    · simp only [counted, StateT.run, support_map, Set.mem_image]
      exact ⟨inner, innerReached, rfl⟩
    · by_cases hp : p query
      · simp only [hp, implies query hp, ite_true] at bound
        omega
      · by_cases hq : q query <;> simp only [hp, hq, ite_true, ite_false] at bound <;> omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped.scoped_invariant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped.scoped_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped.counted_mono' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingScoped.counted_mono

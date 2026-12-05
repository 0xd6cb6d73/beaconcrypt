-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsPlaintext
import BeaconcryptCore.Computational.FinitePartitionQueryBounds

/-! Finite active query classes compose their actual all-state costs. Queries outside those classes may occur without a new source cap, but must cost zero in the target resource. This local algebra retains the full result/state and every possible dependent reply; concrete callbacks supply its step facts internally. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

private def permits {Kind ι : Type} (classify : ι → Option Kind) (query : ι) (budget : Kind → Nat) : Prop :=
  match classify query with
  | none => True
  | some kind => 0 < budget kind

private def spend {Kind ι : Type} [DecidableEq Kind]
    (classify : ι → Option Kind) (query : ι) (budget : Kind → Nat) : Kind → Nat :=
  match classify query with
  | none => budget
  | some kind => Function.update budget kind (budget kind - 1)

private theorem structural_partial {Kind ι A : Type} [DecidableEq Kind] {spec : OracleSpec ι}
    (classify : spec.Domain → Option Kind) (work : OracleComp spec A) (budget : Kind → Nat)
    (bounded : ∀ kind, work.IsQueryBoundP (fun query => classify query = some kind) (budget kind)) :
    IsQueryBound work budget (permits classify) (spend classify) := by
  induction work using OracleComp.inductionOn generalizing budget with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [isQueryBoundP_query_bind_iff] at bounded
    rw [isQueryBound_query_bind_iff]
    cases active : classify query with
    | none =>
      simp only [permits, spend, active]
      refine ⟨trivial, fun answer => ih answer budget ?_⟩
      intro kind
      simpa only [active, reduceCtorEq, ite_false] using (bounded kind).2 answer
    | some selected =>
      simp only [permits, spend, active]
      refine ⟨by simpa only [active, not_true_eq_false, false_or] using (bounded selected).1,
        fun answer => ih answer _ ?_⟩
      intro kind
      by_cases same : selected = kind
      · subst kind
        simpa only [active, ite_true, Function.update_self] using (bounded selected).2 answer
      · simpa only [active, Option.some.injEq, same, ite_false, Function.update_of_ne (Ne.symm same)] using
          (bounded kind).2 answer

/-- Bounds on every active source class and all-state target steps imply the exact public weighted sum. Unclassified queries need no cap and contribute zero. -/
theorem partial_weighted_bound {Kind ι κ A S : Type} [Fintype Kind] [DecidableEq Kind]
    {spec : OracleSpec ι} {target : OracleSpec κ}
    (classify : spec.Domain → Option Kind) (cost budget : Kind → Nat)
    (impl : QueryImpl spec (StateT S (OracleComp target)))
    (predicate : target.Domain → Prop) [DecidablePred predicate]
    (work : OracleComp spec A)
    (bounded : ∀ kind, work.IsQueryBoundP (fun query => classify query = some kind) (budget kind))
    (step : ∀ query before, ((impl query).run before).IsQueryBoundP predicate
      ((classify query).elim 0 cost)) (before : S) :
    ((simulateQ impl work).run before).IsQueryBoundP predicate (∑ kind, cost kind * budget kind) := by
  exact (structural_partial classify work budget bounded).simulateQ_run_of_step
    (combine := Nat.add) (mapBudget := FinitePartitionQueryBounds.bill cost)
    (stepBudget := fun query _ => (classify query).elim 0 cost)
    (fun first rest => isQueryBoundP_bind first (fun value _ => rest value))
    (fun query _ state _ => step query state)
    (fun query current allowed => by
      cases active : classify query with
      | none =>
        simp only [active, Option.elim_none, spend]
        change 0 + FinitePartitionQueryBounds.bill cost current = FinitePartitionQueryBounds.bill cost current
        exact Nat.zero_add _
      | some selected =>
        have positive : 0 < current selected := by simpa only [permits, active] using allowed
        simp only [active, Option.elim_some, spend]
        change cost selected + FinitePartitionQueryBounds.bill cost
          (Function.update current selected (current selected - 1)) = FinitePartitionQueryBounds.bill cost current
        exact FinitePartitionQueryBounds.bill_step cost current selected positive) before

/-- One selected source category may have an arbitrary fixed target cost while every other source query costs zero, uniformly over complete entering states. -/
theorem state_class_bound {ι κ A S : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (p : spec.Domain → Prop) [DecidablePred p]
    (q : target.Domain → Prop) [DecidablePred q]
    (impl : QueryImpl spec (StateT S (OracleComp target)))
    (work : OracleComp spec A) (count cost : Nat) (bounded : work.IsQueryBoundP p count)
    (step : ∀ query before, ((impl query).run before).IsQueryBoundP q (if p query then cost else 0))
    (before : S) : ((simulateQ impl work).run before).IsQueryBoundP q (count * cost) := by
  have result := partial_weighted_bound (fun query => if p query then some () else none)
    (fun _ : Unit => cost) (fun _ : Unit => count) impl q work
    (fun kind => by
      cases kind
      apply (isQueryBoundP_congr_pred (p' := p) ?_).mpr bounded
      intro query
      by_cases counted : p query <;> simp [counted])
    (fun query state => by
      by_cases counted : p query <;> simpa only [counted, ite_true, ite_false, Option.elim_some, Option.elim_none] using step query state)
    before
  simpa only [Fintype.sum_unique, Nat.mul_comm] using result

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.partial_weighted_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.partial_weighted_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.state_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.state_class_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.partial_weighted_bound includes [
  BeaconcryptCore.Computational.FinitePartitionQueryBounds.bill_step,
  OracleComp.IsQueryBound.simulateQ_run_of_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.state_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.partial_weighted_bound]

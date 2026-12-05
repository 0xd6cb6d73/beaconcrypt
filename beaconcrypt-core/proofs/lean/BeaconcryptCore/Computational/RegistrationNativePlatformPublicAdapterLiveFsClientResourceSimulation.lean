-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Structural scalar-cost simulation preserves complete state and all adaptive reply continuations. Zero-cost source administration requires no independent query cap. Concrete source clients instantiate the per-query premise internally. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation
open PqxdhRecordLiftCtxProgramBounds (Weighted)

/-- Exact source cost accounting transports to selective target calls through a full stateful interpreter. This is a generic structural rule, not a security caller premise. -/
theorem weighted_count_run {I J Value State : Type} {source : OracleSpec I} {target : OracleSpec J}
    (sourceCost : source.Domain → Nat) (predicate : target.Domain → Prop) [DecidablePred predicate]
    (impl : QueryImpl source (StateT State (OracleComp target)))
    (work : OracleComp source Value) (cap : Nat)
    (bounded : Weighted sourceCost work cap)
    (step : ∀ query before, ((impl query).run before).IsQueryBoundP predicate (sourceCost query))
    (before : State) :
    ((simulateQ impl work).run before).IsQueryBoundP predicate cap := by
  exact bounded.simulateQ_run_of_step
    (combine := fun left right : Nat => left + right) (mapBudget := id)
    (stepBudget := fun query _ => sourceCost query)
    (fun first rest => isQueryBoundP_bind first (fun value _ => rest value))
    (fun query _ current _ => step query current)
    (fun query budget allowed => by dsimp; omega) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation.weighted_count_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation.weighted_count_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation.weighted_count_run includes [OracleComp.isQueryBoundP_bind]

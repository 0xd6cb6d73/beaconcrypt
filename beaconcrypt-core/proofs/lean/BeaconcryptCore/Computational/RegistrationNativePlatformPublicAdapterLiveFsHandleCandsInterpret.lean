-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer
/-! Interpreting the base service commutes exactly with the original client and Word stack. The full client and private states are retained, with no restriction on the base answers. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {ιA ιB ιC ClientState WordState : Type}
variable {A : OracleSpec ιA} {B : OracleSpec ιB} {C : OracleSpec ιC}

theorem stack_base_query (base : QueryImpl C ProbComp)
    (outer : QueryImpl A (StateT ClientState (OracleComp B)))
    (inner : QueryImpl B (StateT WordState (OracleComp C)))
    (query : A.Domain) (before : ClientState) (privateState : WordState) :
    simulateQ base ((stack outer inner query).run (before, privateState)) =
      (stack outer (base.mapStateTBase inner) query).run (before, privateState) := by
  simp only [stack_apply, simulateQ_map, QueryImpl.simulateQ_mapStateTBase_run]
/-- Exact handler equality moves the same base interpreter beneath the client stack. -/
theorem stack_base (base : QueryImpl C ProbComp)
    (outer : QueryImpl A (StateT ClientState (OracleComp B)))
    (inner : QueryImpl B (StateT WordState (OracleComp C))) :
    base.mapStateTBase (stack outer inner) = stack outer (base.mapStateTBase inner) := by
  funext query state
  exact stack_base_query base outer inner query state.1 state.2

/-- The entire adaptive run retains the same full flattened result after base interpretation. -/
theorem stack_base_run {Value : Type} (base : QueryImpl C ProbComp)
    (outer : QueryImpl A (StateT ClientState (OracleComp B)))
    (inner : QueryImpl B (StateT WordState (OracleComp C)))
    (work : OracleComp A Value) (before : ClientState × WordState) :
    simulateQ base ((simulateQ (stack outer inner) work).run before) =
      (simulateQ (stack outer (base.mapStateTBase inner)) work).run before := by
  rw [QueryImpl.simulateQ_mapStateTBase_run, stack_base]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.stack_base_query' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.stack_base_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.stack_base' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.stack_base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.stack_base_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.stack_base_run

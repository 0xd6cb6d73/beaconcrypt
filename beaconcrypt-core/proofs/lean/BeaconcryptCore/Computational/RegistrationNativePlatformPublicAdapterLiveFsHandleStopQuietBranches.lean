-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietLenses
/-! Original Rust result continuations select pure failures/refusals or their actual certified callback. These generic structural helpers preserve every result branch and reached state; callers discharge the local callback certificate from concrete leaves. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (CellSpec)

/-- Mapping a StateT result changes no query and retains the actual reached state. -/
theorem state_map_quiet {State A B : Type} (f : A → B) (work : StateT State (OracleComp CellSpec) A)
    (quiet : ∀ state, (work.run state).AllQueriesSatisfy NonReveal) (state : State) :
    ((f <$> work).run state).AllQueriesSatisfy NonReveal := by
  simp only [StateT.run_map]
  exact quiet_map _ _ (quiet state)

/-- A Rust result continuation keeps its failure/divergence branches pure. -/
theorem rust_branch_quiet {State A B : Type} (action : RustM A)
    (next : A → StateT State (OracleComp CellSpec) (RustM B))
    (quiet : ∀ value state, ((next value).run state).AllQueriesSatisfy NonReveal) (state : State) :
    ((match action with
      | .ok value => next value
      | .fail error => pure (.fail error)
      | .div => pure .div).run state).AllQueriesSatisfy NonReveal := by
  cases action with
  | ok value => exact quiet value state
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _

/-- A Rust Result continuation additionally retains the exact rejected control state. -/
theorem result_branch_quiet {State A B Rejected : Type} (action : RustM (core.result.Result A Rejected))
    (next : A → StateT State (OracleComp CellSpec) (RustM (core.result.Result B Rejected)))
    (quiet : ∀ value state, ((next value).run state).AllQueriesSatisfy NonReveal) (state : State) :
    ((match action with
      | .ok (.Ok value) => next value
      | .ok (.Err previous) => pure (.ok (.Err previous))
      | .fail error => pure (.fail error)
      | .div => pure .div).run state).AllQueriesSatisfy NonReveal := by
  cases action with
  | ok value => cases value with
    | Ok value => exact quiet value state
    | Err previous => exact allQueriesSatisfy_pure _ _
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_map_quiet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_map_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.rust_branch_quiet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.rust_branch_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.result_branch_quiet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.result_branch_quiet

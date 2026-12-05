-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCurrentBegin
/-! Actual configured reservation is the original successful Unit action. Current afterAuthentication retains both original replay views around that reservation and enters begin from the same reached mask; its supported allocation follows internally from the same actual empty consumed list. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat} (initial : RegistrationNativeExperiment.Initial n Unit control)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
variable (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
variable (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)

/-- The actual configured reservation executes its original successful action and retains the same complete state. -/
theorem control_current_reserve_run (before : List (Option Handle) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary .reserve) before = pure (true, before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  have reservation : cfg.reserveRegistration = pure true := rfl
  simp only [currentRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, acceptHandlerH, serverSideH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run]
  rw [reservation]
  simp only [platformWorkH, nativeWorkH, StateT.run]
  rfl

/-- Both original replay checks remain around actual reservation; the first absence is derived from the same reached empty consumed list. -/
theorem control_after_authentication_run (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated) before =
      currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated) (observedMask before) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication, current_bind_run, current_view_run, pure_bind]
  simp only [empty, List.contains_nil, Bool.false_eq_true, ite_false]
  rw [current_bind_run, control_current_reserve_run initial prepared exposed index world stop, pure_bind]
  rfl

/-- Actual afterAuthentication derives supported token allocation through both retained replay checks and original reservation. -/
theorem control_after_authentication_supported (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧ after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_current_begin_supported initial prepared exposed index world stop
    authenticated (observedMask before) empty
  refine ⟨ready, after, ?_, fields⟩
  rw [control_after_authentication_run initial prepared exposed index world stop authenticated before empty]
  exact member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_reserve_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_reserve_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_supported

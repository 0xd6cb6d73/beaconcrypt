-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlReferenceSupport
/-! Literal Current view and pin queries expose the current full frontend only after the original native mask. Their complete run equations retain the same observations, provider, receipts and root cache; the actual Current interpreter is kept unchanged for composing replay and authentication gates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- The original observed native mask retains the complete non-native state and incoming observations. -/
def observedMask {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : List (Option Handle) × StateH n source P KemSK) :=
  (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2))

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
variable (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)

/-- The unchanged actual Current AST runs with its original handler, reservation action and complete observed state. -/
noncomputable def currentRun {Value : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK) :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    ((simulateQ (acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index) work).run before)

/-- Original Current view returns its own control and consumed IDs at the actual masked state. -/
theorem current_view_run (before : List (Option Handle) × StateH n source P KemSK) :
    currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary .view) before =
      pure ((⟨before.2.1.1.server.control, before.2.1.1.server.consumed⟩ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View), observedMask before) := by
  simp only [currentRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, acceptHandlerH, serverSideH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run, StateT.run_pure, map_pure, pure_bind, simulateQ_pure]
  rfl

/-- Original Current pin returns the same complete current authentication pin after its original mask. -/
theorem current_pin_run (before : List (Option Handle) × StateH n source P KemSK) :
    currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary .pin) before =
      pure (.ok (.Some before.2.1.1.server.pin), observedMask before) := by
  simp only [currentRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, acceptHandlerH, serverSideH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run, StateT.run_pure, map_pure, pure_bind, simulateQ_pure]
  rfl

/-- Pure actual Current work retains its complete incoming observed state. -/
theorem current_pure_run {Value : Type} (value : Value)
    (before : List (Option Handle) × StateH n source P KemSK) :
    currentRun cfg exposed index world stop (pure value) before = pure (value, before) := by
  simp only [currentRun, simulateQ_pure, StateT.run_pure]

/-- Actual Current sequencing uses its own complete reached observed state for the next original action. -/
theorem current_bind_run {A B : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A)
    (next : A → OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec B) (before : List (Option Handle) × StateH n source P KemSK) :
    currentRun cfg exposed index world stop (work >>= next) before = (do
      let actual ← currentRun cfg exposed index world stop work before
      currentRun cfg exposed index world stop (next actual.1) actual.2) := by
  simp only [currentRun, simulateQ_bind, StateT.run_bind]

/-- The literal Current retention lift executes the same actual reference client and complete poststate. -/
theorem current_reference_run (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK) :
    currentRun cfg exposed index world stop
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client server .Fresh authenticated)) before =
      referenceClientRun cfg cfg.reserveRegistration exposed index world stop server authenticated before := by
  simp only [currentRun, referenceClientRun, QueryImpl.simulateQ_compose]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observedMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observedMask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.currentRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.currentRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_view_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_view_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_pin_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_pin_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_pure_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_pure_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_bind_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_bind_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_reference_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_reference_run

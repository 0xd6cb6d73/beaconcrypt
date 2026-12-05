-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningAdmission
/-! Beacon installation keeps its original physical owner readiness guard, one administrative charge, complete reached state and final uniform mask. Local public phase publication follows the original copy and physical installation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- An actually ready physical owner is installed after exactly the original administrative precharge. -/
theorem install_beacon_kernel_ready (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : KernelH) (before : WorldH n)
    (ready : before.owners[owner]? = some (.inactive .initSent)) :
    installBeaconKernelH owner shell kernel before =
      (true, {(chargeKindH .administrative before) with
        owners := before.owners.set owner (.established shell kernel)}) := by
  unfold installBeaconKernelH
  have entered : beaconReadyH (chargeKindH .administrative before) owner = true := by
    simp only [beaconReadyH, chargeKindH, ready]
  simp only [entered, ite_true]
  rfl

/-- The exact complete H installation result retains all provider, platform, root-cache and observation coordinates and applies the original post-call mask. -/
theorem beacon_install_kernel_run (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : KernelH) (before : StateH n source P KemSK) :
    let actual := installBeaconKernelH owner shell kernel before.1.1.server.world.world
    (beaconInstallKernelH owner shell kernel).run before =
      pure (actual.1, ((maskNativeH {before.1.1 with server := {before.1.1.server with
        world := {before.1.1.server.world with world := actual.2}}}, before.1.2), before.2)) := by
  rfl

/-- The original local phase write updates the current stored owner and keeps every historical field and reached external state. -/
theorem beacon_phase_run (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((((beaconPhaseH index phase).run owners).run environment).run before) =
      pure ((((), match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := phase}), environment), before) := by
  rfl

/-- Successful actual installation copies the application, charges the real physical owner once and updates only the current local owner's public phase before the outer reached-state commit. -/
theorem beacon_install_ready_run (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (ready : before.2.1.1.server.world.world.owners[owner.worldOwner]? = some (.inactive .initSent)) :
    let shell : PqxdhRecordLiftInterface.BeaconShell :=
      ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
    let entered := chargeKindH .administrative before.2.1.1.server.world.world
    let installed := {entered with owners := entered.owners.set owner.worldOwner (.established shell completed.kernel)}
    let reached : StateH n source P KemSK :=
      ((maskNativeH {before.2.1.1 with server := {before.2.1.1.server with
        world := {before.2.1.1.server.world with world := installed}}}, before.2.1.2), before.2.2)
    let published := match owners[index]? with
      | none => owners
      | some current => owners.set index {current with phase := .established ⟨completed.control, completed.binding, completed.application⟩}
    ((((beaconInstallH index owner completed).run owners).run environment).run before) =
      pure (((.ok (some (TranscriptAuthParts.absSlice completed.application)), published), environment),
        (before.1, reached)) := by
  dsimp only
  have copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application =
      .ok completed.application := AdapterPublicWrapperCopy.bytes completed.application
  unfold beaconInstallH
  rw [copied]
  simp only [StateT.run_bind]
  have base : ((((beaconBaseH (liftObservedH (beaconInstallKernelH owner.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel))).run
      owners).run environment).run before) =
      pure (((true, owners), environment), (before.1,
        ((maskNativeH {before.2.1.1 with server := {before.2.1.1.server with world :=
          {before.2.1.1.server.world with world := {(chargeKindH .administrative before.2.1.1.server.world.world) with
            owners := before.2.1.1.server.world.world.owners.set owner.worldOwner
              (.established ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel)}}}},
          before.2.1.2), before.2.2))) := by
    simp only [beaconBaseH, StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, beacon_install_kernel_run]
    simp only [install_beacon_kernel_ready _ _ _ _ ready, map_pure]
  rw [base]
  simp only [pure_bind, ite_true, StateT.run_bind, StateT.run_pure]
  rw [beacon_phase_run]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.install_beacon_kernel_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.install_beacon_kernel_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_kernel_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_kernel_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_phase_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_phase_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_ready_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_ready_run

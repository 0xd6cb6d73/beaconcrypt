-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureOpened
/-! Literal Finish installation: the actual U8 copy succeeds internally, then the original typed installation either publishes the same completion or performs the real abort from its charged reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement
open CtxRomAuth PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Publish only the selected present frontend owner and keep the actual completed application. -/
def publishCompleted (index : Nat)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) : RegistrationNativeBeaconFrontend.State source :=
  match owners[index]? with
  | none => owners
  | some current => owners.set index {current with
      phase := .established ⟨completed.control, completed.binding, completed.application⟩}

/-- The actual local publication retains every detached environment, observation and full Word coordinate. -/
theorem completed_phase_run (index : Nat)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      State n source P KemSK) :
    ((((phaseBase index (.established ⟨completed.control, completed.binding, completed.application⟩)).run owners).run
      environment).run before) = pure ((((), publishCompleted index completed owners), environment), before) := rfl

/-- The actual typed installation charges once, applies its original initSent guard and masks only the reached current state. -/
theorem install_word_run (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : State n source P KemSK) :
    (beaconInstallWord owner shell kernel).run before =
      pure ((installBeaconKernel owner shell kernel before.1.1.server.world.world).1,
        maskCurrentSlotState (replaceRecord (installBeaconKernel owner shell kernel before.1.1.server.world.world).2 before)) := rfl

/-- Remove only the internally successful actual U8 copy; all installation and refusal work remains in its original order. -/
theorem install_copy_run (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    installContinuation (n := n) (P := P) (KemSK := KemSK) index owner completed =
      (do let installed ← beaconInstallBase owner.worldOwner
            ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
          installSuffix index owner completed completed.application installed) := by
  simp only [installContinuation, alloc.slice.Slice.to_vec, AdapterPublicWrapperCopy.bytes]

/-- The exact whole local installation result retains the first charge on refusal and aborts from that same reached state. -/
theorem install_continuation_run (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      State n source P KemSK) :
    ((((installContinuation index owner completed).run owners).run environment).run before) =
      (let installed := installBeaconKernel owner.worldOwner
          ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
          completed.kernel before.2.1.1.server.world.world
       let reached := maskCurrentSlotState (replaceRecord installed.2 before.2)
       if installed.1 then
         pure ((((.ok (some (TranscriptAuthParts.absSlice completed.application)),
           publishCompleted index completed owners), environment), (before.1, reached)))
       else
         (fun result => ((((.ok none : RustM (Option Pqxdh.Bytes)), owners), environment),
           (before.1, result.2))) <$>
           (World.maskedQueries (.inr (.advanceOwner owner.worldOwner .aborted))).run reached) := by
  rw [install_copy_run]
  simp only [StateT.run_bind]
  unfold beaconInstallBase
  simp only [StateT.run, beaconInstallWord, map_pure, pure_bind]
  split <;> rename_i outcome
  · simp only [installSuffix, outcome, ite_true]
    rfl
  · simp only [installSuffix, outcome]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishCompleted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishCompleted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completed_phase_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.completed_phase_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_copy_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_copy_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_continuation_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_copy_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries]

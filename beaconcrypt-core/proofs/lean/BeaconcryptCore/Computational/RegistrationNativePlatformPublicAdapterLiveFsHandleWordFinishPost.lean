-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordOpening
/-! The first-opening continuation retains every actual copy, admission, installation and abort branch. The physical World owner receives the opaque kernel, while the original public owner index receives only the established public phase at the original commit boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section FinishPost
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- The original local phase transition remains separate from persistent Native state until outer Finish commit. -/
noncomputable def beaconPhaseH (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) Unit :=
  frontendObservedH (RegistrationNativeBeaconFrontend.updatePhase index phase) (by
    unfold RegistrationNativeBeaconFrontend.updatePhase
    exact RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet _)

/-- Actual typed Beacon installation preserves the source World mask and its single administrative charge. -/
noncomputable def beaconInstallKernelH (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Bool :=
  finishNativeH (worldWorkH fun before => pure (installBeaconKernelH owner shell kernel before))

/-- Application copying precedes physical installation; success alone publishes the established local phase. -/
noncomputable def beaconInstallH (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)) :=
  match CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok copied => do
      let shell : PqxdhRecordLiftInterface.BeaconShell :=
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
      let installed ← beaconBaseH (liftObservedH (beaconInstallKernelH owner.worldOwner shell completed.kernel))
      if installed then
        beaconPhaseH index (.established ⟨completed.control, completed.binding, completed.application⟩)
        pure (.ok (some (TranscriptAuthParts.absSlice copied)))
      else beaconRejectedH owner (.ok none : RustM (Option Pqxdh.Bytes))

/-- Agreement, record and installation results follow the original exact abort and publication continuation. -/
noncomputable def beaconPostH (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)) :=
  match ready with
  | .fail error => beaconRejectedH owner (.fail error : RustM (Option Pqxdh.Bytes))
  | .div => beaconRejectedH owner (.div : RustM (Option Pqxdh.Bytes))
  | .ok none => beaconRejectedH owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (some value) => do
      let opened ← openingInitialH setup wire value
      match opened with
      | .fail error => beaconRejectedH owner (.fail error : RustM (Option Pqxdh.Bytes))
      | .div => beaconRejectedH owner (.div : RustM (Option Pqxdh.Bytes))
      | .ok (.Err _) => beaconRejectedH owner (.ok none : RustM (Option Pqxdh.Bytes))
      | .ok (.Ok established) => beaconInstallH index owner established

end FinishPost
#guard_full_output_values beaconInstallH includes [CoreModels.alloc.slice.Slice.to_vec, installBeaconKernelH]
#guard_full_output_values beaconPostH includes [openingInitialH, beaconRejectedH, beaconInstallH]
#guard_full_output_values beaconPostH excludes [renderNative, renderKernel]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPhaseH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPhaseH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallKernelH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallKernelH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPostH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPostH

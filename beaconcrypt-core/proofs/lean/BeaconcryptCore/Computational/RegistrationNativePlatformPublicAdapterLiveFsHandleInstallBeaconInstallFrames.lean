-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInstallBody
/-! Every actual installation branch preserves private root references and permanent receipts. Physical World changes, masks and local publication remain present in their reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

theorem beacon_install_kernel_frame (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (before : StateH n source P KemSK) (result : Bool × StateH n source P KemSK)
    (supported : result ∈ support ((beaconInstallKernelH owner shell kernel).run before)) : ReferenceFrame before result.2 := by
  simp only [beaconInstallKernelH, finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact referenceFrame_trans before actual.2 _ (world_frame _ before actual first) (mask_frame actual.2)

private theorem base_frame (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (framed : ∀ state actual, actual ∈ support (work.run state) → ReferenceFrame state actual.2)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((beaconBaseH (liftObservedH work)).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  simp only [beacon_base_run, lift_observed_run, Functor.map_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact framed before.2 actual first

theorem beacon_install_base_frame (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((beaconBaseH (liftObservedH (beaconInstallKernelH owner shell kernel))).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 :=
  base_frame _ (fun state actual first => beacon_install_kernel_frame owner shell kernel state actual first)
    owners environment before result supported

theorem beacon_phase_frame (publicIndex : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((Unit × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((beaconPhaseH publicIndex phase).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := frontend_frame _ _ owners environment before result supported

theorem beacon_install_frame (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((beaconInstallH publicIndex owner completed).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
    simp only [beaconInstallH, copied, StateT.run_pure, mem_support_pure_iff] at supported
    exact supported.symm ▸ referenceFrame_refl before.2
  | div =>
    simp only [beaconInstallH, copied, StateT.run_pure, mem_support_pure_iff] at supported
    exact supported.symm ▸ referenceFrame_refl before.2
  | ok application =>
    simp only [beaconInstallH, copied, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, first, rest⟩ := supported
    have earlier := beacon_install_base_frame owner.worldOwner
      ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel
      owners environment before actual first
    apply referenceFrame_trans before.2 actual.2.2 result.2.2 earlier
    cases installed : actual.1.1.1 with
    | false =>
      simp only [installed, Bool.false_eq_true, ite_false] at rest
      exact beacon_rejected_frame owner (.ok none : RustM (Option Pqxdh.Bytes)) actual.1.1.2 actual.1.2 actual.2 result rest
    | true =>
      simp only [installed, ite_true, StateT.run_bind, mem_support_bind_iff] at rest
      obtain ⟨published, phaseSupport, finalSupport⟩ := rest
      have phaseFrame := beacon_phase_frame publicIndex
        (.established ⟨completed.control, completed.binding, completed.application⟩)
        actual.1.1.2 actual.1.2 actual.2 published phaseSupport
      simp only [StateT.run_pure, mem_support_pure_iff] at finalSupport
      exact finalSupport.symm ▸ phaseFrame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_kernel_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_kernel_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_base_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_base_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_phase_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_phase_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_frame

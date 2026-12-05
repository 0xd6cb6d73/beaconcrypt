-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFirst
/-! A successful actual typed installation stores the same completed kernel at its own physical coordinate. The same reached table selects the exact raw-or-length application publication; local supported-branch facts are supplied internally in Finish composition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}

/-- The actual successful install retains its exact shell/kernel in the same owner's physical slot. -/
theorem install_beacon_success_lookup (before : RecordState n) (owner : Nat) (shell : BeaconShell)
    (kernel : Kernel) (success : (installBeaconKernel owner shell kernel before).1 = true) :
    (installBeaconKernel owner shell kernel before).2.owners[owner]? = some (.established shell kernel) := by
  unfold installBeaconKernel at success ⊢
  dsimp only at success ⊢
  split
  · rename_i ready
    have bound : owner < before.owners.length := by
      change beaconReady before owner = true at ready
      unfold beaconReady at ready
      cases found : before.owners[owner]? with
      | none => simp only [found, Bool.false_eq_true] at ready
      | some phase =>
        rcases List.getElem?_eq_some_iff.mp found with ⟨bound, _⟩
        exact bound
    exact List.getElem?_set_self (by exact bound)
  · rename_i refused
    simp only [refused, ite_false, Bool.false_eq_true] at success

/-- The new physical selection flag is exactly the installed kernel's own receive-lineage flag. -/
theorem physical_lineage_install_at (before : RecordState n) (owner : Nat) (shell : BeaconShell)
    (kernel : Kernel) (success : (installBeaconKernel owner shell kernel before).1 = true) :
    physicalInitialLineage (n := n) (installBeaconKernel owner shell kernel before).2.owners owner =
      initialReceiveLineage kernel := by
  unfold physicalInitialLineage
  rw [install_beacon_success_lookup before owner shell kernel success]

/-- The same frontend owner's mask reads that exact successfully installed physical coordinate. -/
theorem erase_completed_installed_at (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : BeaconShell) (kernel : Kernel)
    (success : (installBeaconKernel owner.worldOwner shell kernel before.server.world.world).1 = true) :
    eraseCompletedFor direction position {before with server := {before.server with world :=
      {before.server.world with world := (installBeaconKernel owner.worldOwner shell kernel before.server.world.world).2}}}
      owner = (if initialSite direction position then initialReceiveLineage kernel else false) := by
  change (if initialSite direction position then
    physicalInitialLineage (n := n)
      (installBeaconKernel owner.worldOwner shell kernel before.server.world.world).2.owners owner.worldOwner
    else false) = _
  rw [physical_lineage_install_at before.server.world.world owner.worldOwner shell kernel success]

/-- The projected lookup keeps the same found frontend owner and successful current physical install. -/
theorem viewed_erase_installed_at (direction : Direction) (position index : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : before.beacons[index]? = some owner)
    (shell : BeaconShell) (kernel : Kernel)
    (success : (installBeaconKernel owner.worldOwner shell kernel before.server.world.world).1 = true) :
    viewedEraseAt (source := source) direction position index
      (nativeView direction position {before with server := {before.server with world :=
        {before.server.world with world := (installBeaconKernel owner.worldOwner shell kernel before.server.world.world).2}}}) =
      (if initialSite direction position then initialReceiveLineage kernel else false) := by
  rw [viewedEraseAt_nativeView]
  simp only [found]
  exact erase_completed_installed_at direction position before owner shell kernel success

/-- At the selected initial site the same successful hidden-lineage install publishes only application suffix length. -/
theorem installed_publication_length (before : Native n source P) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : before.beacons[index]? = some owner)
    (shell : BeaconShell)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (success : (installBeaconKernel owner.worldOwner shell completed.kernel before.server.world.world).1 = true)
    (lineage : initialReceiveLineage completed.kernel = true) :
    let reached := {before with server := {before.server with world :=
      {before.server.world with world := (installBeaconKernel owner.worldOwner shell completed.kernel before.server.world.world).2}}}
    nativeView .serverToBeacon 0 {reached with beacons := publishCompleted index completed reached.beacons} =
      publishViewedCompletion (source := source) index completed.control completed.binding
        (.inr completed.application.val.length) (nativeView .serverToBeacon 0 reached) := by
  let reached : Native n source P := {before with server := {before.server with world :=
    {before.server.world with world := (installBeaconKernel owner.worldOwner shell completed.kernel before.server.world.world).2}}}
  have selected : viewedEraseAt (source := source) .serverToBeacon 0 index
      (nativeView .serverToBeacon 0 reached) = true := by
    rw [viewed_erase_installed_at .serverToBeacon 0 index before owner found shell completed.kernel success]
    rw [lineage]
    rfl
  simpa only [selected, applicationView, ite_true] using
    nativeView_publish_completed .serverToBeacon 0 reached index completed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_beacon_success_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_beacon_success_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_install_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_install_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erase_completed_installed_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erase_completed_installed_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewed_erase_installed_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewed_erase_installed_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.installed_publication_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.installed_publication_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.installed_publication_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_publish_completed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewed_erase_installed_at]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_install_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_beacon_success_lookup]

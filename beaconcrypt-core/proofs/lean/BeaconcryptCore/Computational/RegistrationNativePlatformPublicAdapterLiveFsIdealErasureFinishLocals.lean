-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInstalled
/-! Detached Finish owners are projected against the same reached physical table. Their actual fresh-state rejoin retains every environment, provider, saved snapshot and cache coordinate. Local successful publication needs only the actual saved physical address, not equality of changing phases or histories. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Detached owner views use the exact same current physical table as the running Word state. -/
def projectedOwners (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) : List (OwnerViewType n source P) :=
  owners.map (beaconOwnerView direction position before)

/-- Current uniform masks do not reclassify any detached completion. -/
theorem projected_owners_mask (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    projectedOwners direction position (maskNative before) owners = projectedOwners direction position before owners := rfl

/-- Detached local metadata changes no physical completion-selection coordinate. -/
theorem projected_owners_env (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env) :
    projectedOwners direction position {before with server := {before.server with world := withEnv before.server.world environment}} owners = projectedOwners direction position before owners := rfl

/-- Refine all detached owner views using the actual new physical table, retaining already hidden suffix lengths. -/
def refreshProjectedOwners (direction : Direction) (position : Nat) (after : NativeServerType n source)
    (owners : List (OwnerViewType n source P)) : List (OwnerViewType n source P) :=
  owners.map (fun owner => refreshOwnerView (n := n) (source := source) (P := P)
    (if initialSite direction position then
      physicalInitialLineage (n := n) after.world.world.owners owner.2.2.2.2.2.2.1 else false) owner)

/-- The actual inactive-only install supplies detached-mask monotonicity internally. -/
theorem projected_owners_install (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat) (shell : BeaconShell) (kernel : Kernel) :
    projectedOwners direction position {before with server := {before.server with world :=
      {before.server.world with world := (installBeaconKernel index shell kernel before.server.world.world).2}}} owners =
      refreshProjectedOwners (source := source) direction position
        {before.server with world := {before.server.world with world :=
          (installBeaconKernel index shell kernel before.server.world.world).2}}
        (projectedOwners direction position before owners) := by
  exact congrArg (fun viewed : NativeViewType n source P => viewed.2.1)
    (nativeView_installed_refresh direction position {before with beacons := owners} index shell kernel)

/-- Replace only the completed phase in the actual indexed detached owner view. -/
def publishProjectedOwners (index : Nat) (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding)
    (application : Slice U8 ⊕ Nat) (owners : List (OwnerViewType n source P)) : List (OwnerViewType n source P) :=
  match owners[index]? with
  | none => owners
  | some owner => owners.set index (publishOwnerView (n := n) (source := source) (P := P) control binding application owner)

/-- The full Native publication and its detached owner-list map use the same actual lookup branches. -/
theorem projected_publication_list (index : Nat) (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding)
    (application : Slice U8 ⊕ Nat) (before : NativeViewType n source P) :
    (publishViewedCompletion (source := source) index control binding application before).2.1 =
      publishProjectedOwners (n := n) (source := source) (P := P) index control binding application before.2.1 := by
  unfold publishViewedCompletion publishProjectedOwners
  cases before.2.1[index]? <;> rfl

/-- Detached publication keeps the full raw application when its actual reached mask is false. -/
theorem projected_owners_publish (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    projectedOwners direction position before (publishCompleted index completed owners) =
      publishProjectedOwners (n := n) (source := source) (P := P) index completed.control completed.binding
        (applicationView
          (viewedEraseAt (source := source) direction position index
            (nativeView direction position {before with beacons := owners})) completed.application)
        (projectedOwners direction position before owners) := by
  exact (congrArg (fun viewed : NativeViewType n source P => viewed.2.1)
    (nativeView_publish_completed direction position {before with beacons := owners} index completed)).trans
      (projected_publication_list index completed.control completed.binding _ _)

/-- The real Finish rejoin consumes already projected locals and the same complete reached slot state. -/
def erasedRejoin (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let current := maskViewedSlot (source := source) before
  let native := current.1.1
  let committed : NativeViewType n source P :=
    ({native.1 with world := withEnv native.1.world environment}, owners,
      native.2.2.1, native.2.2.2.1, native.2.2.2.2)
  maskViewedSlot (source := source) (commitViewedNative (source := source) committed current)

/-- No owner/environment frame is assumed: rejoin projects its actual supplied locals over its actual reached state. -/
theorem rejoin_view (direction : Direction) (position : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env) (before : State n source P KemSK) :
    slotView direction position (rejoin owners environment before) =
      erasedRejoin (source := source) (projectedOwners direction position before.1.1 owners)
        environment (slotView direction position before) := rfl

/-- Publication needs only the same physical address at the actual current frontend index. -/
theorem detached_installed_publication_length (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (shell : BeaconShell)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (success : (installBeaconKernel saved.worldOwner shell completed.kernel before.server.world.world).1 = true)
    (lineage : initialReceiveLineage completed.kernel = true) :
    let reached := {before with server := {before.server with world :=
      {before.server.world with world := (installBeaconKernel saved.worldOwner shell completed.kernel before.server.world.world).2}}}
    projectedOwners .serverToBeacon 0 reached (publishCompleted index completed owners) =
      publishProjectedOwners (n := n) (source := source) (P := P) index completed.control completed.binding
        (.inr completed.application.val.length) (projectedOwners .serverToBeacon 0 reached owners) := by
  have actualSuccess : (installBeaconKernel current.worldOwner shell completed.kernel before.server.world.world).1 = true := by
    rw [address]
    exact success
  have actual := (congrArg (fun viewed : NativeViewType n source P => viewed.2.1)
    (installed_publication_length {before with beacons := owners} index current found shell completed actualSuccess lineage)).trans
      (projected_publication_list index completed.control completed.binding _ _)
  rw [address] at actual
  exact actual

/-- The actual administrative charge cannot change any detached completion mask. -/
theorem projected_owners_charge (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) (kind : EffectKind) :
    projectedOwners direction position {before with server := {before.server with world :=
      {before.server.world with world := RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind kind before.server.world.world}}}
      owners = projectedOwners direction position before owners := rfl

/-- The actual inactive-only advancement preserves every detached owner view without a caller phase condition. -/
theorem projected_owners_advance (direction : Direction) (position : Nat) (before : Native n source P)
    (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat) (phase : InactivePhase) :
    projectedOwners direction position {before with server := {before.server with world :=
      {before.server.world with world := (advanceRecord index phase before.server.world.world).2}}} owners =
      projectedOwners direction position before owners := by
  exact congrArg (fun viewed : NativeViewType n source P => viewed.2.1)
    (nativeView_advance_record direction position {before with beacons := owners} index phase)

/-- A Finish reply keeps its full raw application when unselected and only suffix length when selected. -/
def finishReplyView (erase : Bool) (reply : RustM (Option Pqxdh.Bytes)) : RustM (Option (Pqxdh.Bytes ⊕ Nat)) :=
  match reply with
  | .fail error => .fail error
  | .div => .div
  | .ok value => .ok (value.map fun bytes => if erase then .inr bytes.length else .inl bytes)

/-- Convert the already selected application carrier to the actual public byte reply carrier. -/
def applicationReplyView (application : Slice U8 ⊕ Nat) : Pqxdh.Bytes ⊕ Nat :=
  match application with
  | .inl raw => .inl (TranscriptAuthParts.absSlice raw)
  | .inr length => .inr length

/-- The actual copied application reply depends on the same raw-or-length application view. -/
theorem finish_reply_application (erase : Bool) (application : Slice U8) :
    finishReplyView erase (.ok (some (TranscriptAuthParts.absSlice application))) =
      .ok (some (applicationReplyView (applicationView erase application))) := by
  cases erase <;> simp only [finishReplyView, applicationView, applicationReplyView,
    ite_true, Bool.false_eq_true, ite_false, Option.map_some, TranscriptAuthParts.absSlice, List.length_map]


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectedOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectedOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshProjectedOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshProjectedOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishProjectedOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishProjectedOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_publication_list' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_publication_list

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_publish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_publish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRejoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRejoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejoin_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejoin_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_installed_publication_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_installed_publication_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_charge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_advance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishReplyView' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishReplyView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.applicationReplyView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.applicationReplyView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_reply_application' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_reply_application

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_install includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_installed_refresh]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.detached_installed_publication_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.installed_publication_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_publication_list]

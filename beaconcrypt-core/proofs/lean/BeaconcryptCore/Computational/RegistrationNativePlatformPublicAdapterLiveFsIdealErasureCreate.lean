-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureCoin
/-! Concrete new-owner updates retain every existing projected application length. Only the new raw owner is projected through the same retained physical server; no representative replaces an existing reached owner. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native RecordState)

/-- Project a newly supplied actual owner using the retained physical server alone. -/
def projectNewOwner {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (before : NativeViewType n source P) : OwnerViewType n source P :=
  beaconOwnerView direction position (disclosureNative (source := source) before) owner

/-- Existing owner representatives do not enter the new owner's projection. -/
theorem projectNewOwner_nativeView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    projectNewOwner direction position owner (nativeView direction position before) =
      beaconOwnerView direction position before owner := rfl

/-- Append the actual new owner's view beside all original projected owners. -/
def appendViewedOwner {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (before : NativeViewType n source P) : NativeViewType n source P :=
  (before.1, before.2.1 ++ [projectNewOwner direction position owner before],
    before.2.2.1, before.2.2.2.1, before.2.2.2.2)

/-- A concrete append retains the same entire existing owner list and all other Native fields. -/
theorem nativeView_append_owner {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    nativeView direction position {before with beacons := before.beacons ++ [owner]} =
      appendViewedOwner direction position owner (nativeView direction position before) := by
  simp only [nativeView, appendViewedOwner, List.map_append, List.map_cons, List.map_nil]
  rfl

/-- Replace just the actual supplied owner at the original index, preserving all other projected owners. -/
def setViewedOwner {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (before : NativeViewType n source P) :
    NativeViewType n source P :=
  (before.1, before.2.1.set index (projectNewOwner direction position owner before),
    before.2.2.1, before.2.2.2.1, before.2.2.2.2)

/-- Concrete indexed replacement preserves the same full Native projection, including absent-index behavior. -/
theorem nativeView_set_owner {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    nativeView direction position {before with beacons := before.beacons.set index owner} =
      setViewedOwner direction position index owner (nativeView direction position before) := by
  simp only [nativeView, setViewedOwner, List.map_set]
  rfl

/-- The exact physical owner-table carrier retained in the original record world. -/
abbrev PhysicalOwnersType (n : Nat) :=
  ViewType (fun before : RecordState n => before.owners)

/-- Read the actual initial receive-lineage flag at one physical owner coordinate. -/
def physicalInitialLineage {n : Nat} (owners : PhysicalOwnersType n) (index : Nat) : Bool :=
  match owners[index]? with
  | some (.established _ kernel) => initialReceiveLineage kernel
  | _ => false

/-- Appending owners with no initial-lineage entry preserves every old or absent lookup flag. -/
theorem physicalInitialLineage_append {n : Nat}
    (before added : PhysicalOwnersType n) (quiet : ∀ index, physicalInitialLineage (n := n) added index = false)
    (index : Nat) :
    physicalInitialLineage (n := n) (before ++ added) index = physicalInitialLineage (n := n) before index := by
  by_cases found : index < before.length
  · simp only [physicalInitialLineage, List.getElem?_append, found, ite_true]
  · have absent : before[index]? = none := List.getElem?_eq_none (Nat.le_of_not_gt found)
    simpa only [physicalInitialLineage, List.getElem?_append, found, ite_false, absent] using
      quiet (index - before.length)

/-- Replace only the literal retained physical owner table. -/
def replaceViewedPhysicalOwners {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (after : PhysicalOwnersType n) (before : NativeViewType n source P) : NativeViewType n source P :=
  replaceViewedServer (source := source)
    {before.1 with world := {before.1.world with world :=
      {before.1.world.world with owners := after}}} before

/-- An actual nonlineage append keeps all existing completion masks; concrete creation discharges quiet locally. -/
theorem nativeView_physical_owners_append {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (added : PhysicalOwnersType n) (quiet : ∀ index, physicalInitialLineage (n := n) added index = false) :
    nativeView direction position {before with server := {before.server with world :=
      {before.server.world with world := {before.server.world.world with
        owners := before.server.world.world.owners ++ added}}}} =
      replaceViewedPhysicalOwners (source := source) (before.server.world.world.owners ++ added)
        (nativeView direction position before) := by
  have same_owner : beaconOwnerView direction position {before with server := {before.server with world :=
      {before.server.world with world := {before.server.world.world with
        owners := before.server.world.world.owners ++ added}}}} = beaconOwnerView direction position before := by
    funext owner
    have same_flag : eraseCompletedFor direction position {before with server := {before.server with world :=
        {before.server.world with world := {before.server.world.world with
          owners := before.server.world.world.owners ++ added}}}} owner =
        eraseCompletedFor direction position before owner := by
      change (if initialSite direction position then
        physicalInitialLineage (n := n) (before.server.world.world.owners ++ added) owner.worldOwner else false) =
        (if initialSite direction position then
          physicalInitialLineage (n := n) before.server.world.world.owners owner.worldOwner else false)
      rw [physicalInitialLineage_append (n := n) _ _ quiet]
    simp only [beaconOwnerView, same_flag]
  simp only [nativeView, replaceViewedPhysicalOwners, replaceViewedServer, same_owner]

#guard_full_output_values projectNewOwner includes [beaconOwnerView]
#guard_full_output_values replaceViewedPhysicalOwners includes [replaceViewedServer]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectNewOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectNewOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectNewOwner_nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectNewOwner_nativeView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.appendViewedOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.appendViewedOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_append_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_append_owner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.setViewedOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.setViewedOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_set_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_set_owner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PhysicalOwnersType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PhysicalOwnersType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physicalInitialLineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physicalInitialLineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physicalInitialLineage_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physicalInitialLineage_append
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedPhysicalOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedPhysicalOwners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_append

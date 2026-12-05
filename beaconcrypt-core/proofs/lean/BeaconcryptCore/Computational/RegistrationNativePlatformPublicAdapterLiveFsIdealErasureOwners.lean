-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInstall
/-! Positional frontend owner facts and the local completion-mask update. The actual cold and command preservation obligations remain internal to the final assembly. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}

/-- Each frontend owner retains the physical index allocated at its table position. -/
def IndexedOwners (owners : RegistrationNativeBeaconFrontend.State source) : Prop :=
  ∀ (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source),
    owners[index]? = some owner → owner.worldOwner = index

/-- The actual empty frontend table has the positional property. -/
theorem indexed_owners_empty : IndexedOwners (source := source) [] := by
  intro index owner found
  simp at found

/-- A concrete local replacement preserves position when it retains the same physical index. -/
theorem indexed_owners_set (owners : RegistrationNativeBeaconFrontend.State source)
    (indexed : IndexedOwners owners) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (position : owner.worldOwner = index) : IndexedOwners (owners.set index owner) := by
  intro i actual found
  rw [List.getElem?_set] at found
  split at found
  · rename_i same
    split at found
    · have value : owner = actual := Option.some.inj found
      subst actual
      exact position.trans same
    · contradiction
  · exact indexed i actual found

/-- Positional lookup gives exact nonaliasing of the selected physical owner inside the same frontend table. -/
theorem indexed_owner_unique (owners : RegistrationNativeBeaconFrontend.State source)
    (indexed : IndexedOwners owners) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : owners[index]? = some owner) (other : RegistrationNativeBeaconFrontend.Owner source)
    (member : other ∈ owners) (same : other.worldOwner = owner.worldOwner) : other = owner := by
  obtain ⟨i, otherFound⟩ := List.mem_iff_getElem?.mp member
  have coordinate : i = index := (indexed i other otherFound).symm.trans (same.trans (indexed index owner found))
  subst i
  exact Option.some.inj (otherFound.symm.trans found)

/-- An unfinished selected frontend owner makes every frontend alias of that physical index unfinished locally. -/
theorem indexed_owner_unfinished (owners : RegistrationNativeBeaconFrontend.State source)
    (indexed : IndexedOwners owners) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : owners[index]? = some owner)
    (unfinished : ∀ completed, owner.phase ≠ .established completed) :
    ∀ other ∈ owners, other.worldOwner = owner.worldOwner →
      ∀ completed, other.phase ≠ .established completed := by
  intro other member same
  rw [indexed_owner_unique owners indexed index owner found other member same]
  exact unfinished

/-- A noncompleted phase is independent of every selected completion-mask Boolean. -/
theorem unfinished_phase_view (phase : RegistrationNativeBeaconFrontend.Phase)
    (unfinished : ∀ completed, phase ≠ .established completed) (left right : Bool) :
    beaconPhaseView left phase = beaconPhaseView right phase := by
  cases phase with
  | established completed => exact False.elim (unfinished completed rfl)
  | _ => rfl

/-- A physical owner update preserves all existing projected applications when its frontend aliases are unfinished. -/
theorem nativeView_physical_owners_set
    (direction : Direction) (position : Nat) (before : Native n source P)
    (index : Nat) (phase : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)
    (unfinished : ∀ owner ∈ before.beacons, owner.worldOwner = index →
      ∀ completed, owner.phase ≠ .established completed) :
    nativeView direction position {before with server := {before.server with world :=
      {before.server.world with world := {before.server.world.world with
        owners := before.server.world.world.owners.set index phase}}}} =
      replaceViewedPhysicalOwners (source := source) (before.server.world.world.owners.set index phase)
        (nativeView direction position before) := by
  have mapped : before.beacons.map (beaconOwnerView direction position {before with server :=
      {before.server with world := {before.server.world with world := {before.server.world.world with
        owners := before.server.world.world.owners.set index phase}}}}) =
      before.beacons.map (beaconOwnerView direction position before) := by
    apply List.map_congr_left
    intro owner member
    by_cases affected : owner.worldOwner = index
    · have samePhase := unfinished_phase_view owner.phase (unfinished owner member affected)
        (eraseCompletedFor direction position {before with server := {before.server with world :=
          {before.server.world with world := {before.server.world.world with
            owners := before.server.world.world.owners.set index phase}}}} owner)
        (eraseCompletedFor direction position before owner)
      simp only [beaconOwnerView, samePhase]
    · have sameFlag : eraseCompletedFor direction position {before with server := {before.server with world :=
          {before.server.world with world := {before.server.world.world with
            owners := before.server.world.world.owners.set index phase}}}} owner =
          eraseCompletedFor direction position before owner := by
        unfold eraseCompletedFor
        dsimp only
        rw [List.getElem?_set_ne (Ne.symm affected)]
      simp only [beaconOwnerView, sameFlag]
  simp only [nativeView, replaceViewedPhysicalOwners, replaceViewedServer, mapped]

/-- Actual completed publication preserves positional ownership without a separate poststate condition. -/
theorem publish_completed_indexed (owners : RegistrationNativeBeaconFrontend.State source)
    (indexed : IndexedOwners owners) (index : Nat)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    IndexedOwners (publishCompleted index completed owners) := by
  unfold publishCompleted
  cases found : owners[index]? with
  | none => exact indexed
  | some owner => exact indexed_owners_set owners indexed index _ (indexed index owner found)

/-- The selected unfinished owner and positional lookup supply the physical-update mask condition internally. -/
theorem nativeView_physical_owners_set_indexed
    (direction : Direction) (position : Nat) (before : Native n source P)
    (indexed : IndexedOwners before.beacons) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : before.beacons[index]? = some owner)
    (unfinished : ∀ completed, owner.phase ≠ .established completed)
    (phase : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel) :
    nativeView direction position {before with server := {before.server with world :=
      {before.server.world with world := {before.server.world.world with
        owners := before.server.world.world.owners.set owner.worldOwner phase}}}} =
      replaceViewedPhysicalOwners (source := source) (before.server.world.world.owners.set owner.worldOwner phase)
        (nativeView direction position before) := by
  exact nativeView_physical_owners_set direction position before owner.worldOwner phase
    (indexed_owner_unfinished before.beacons indexed index owner found unfinished)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.IndexedOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.IndexedOwners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owners_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owners_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owners_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owners_set

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owner_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owner_unique

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owner_unfinished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owner_unfinished

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.unfinished_phase_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.unfinished_phase_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_set

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_completed_indexed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_completed_indexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_set_indexed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_set_indexed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_set_indexed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_physical_owners_set,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owner_unfinished]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_completed_indexed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.indexed_owners_set]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativeOwnerFields
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Handle validity follows each stored owner handle and actual pool row, independently of owner position and public-key aliases. Birth and metadata frames provide the shared list interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles
open PqxdhKemIndCca
variable {KemSK : Type} {source : RegistrationNativeMldsa.Source}

def ownerHandles (owners : RegistrationNativeBeaconFrontend.State source) : List (Nat × MlKem768PublicKey) :=
  owners.map fun owner => (owner.kemHandle, owner.kemPublic)

def Valid (keys : List (MlKem768PublicKey × KemSK)) (owners : RegistrationNativeBeaconFrontend.State source) : Prop :=
  ∀ owner ∈ owners, ∃ pair, keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic

theorem valid_empty : Valid ([] : List (MlKem768PublicKey × KemSK)) ([] : RegistrationNativeBeaconFrontend.State source) := by
  intro owner absent
  simp at absent

theorem valid_row (keys : List (MlKem768PublicKey × KemSK)) (owners : RegistrationNativeBeaconFrontend.State source)
    (prior : Valid keys owners) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : owners[index]? = some owner) :
    ∃ pair, keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic :=
  prior owner (List.mem_of_getElem? found)

theorem valid_frame (keys : List (MlKem768PublicKey × KemSK))
    (before after : RegistrationNativeBeaconFrontend.State source) (prior : Valid keys before)
    (same : ownerHandles after = ownerHandles before) : Valid keys after := by
  intro owner present
  have image : (owner.kemHandle, owner.kemPublic) ∈ ownerHandles before := by
    rw [← same]
    exact List.mem_map.mpr ⟨owner, present, rfl⟩
  obtain ⟨original, member, fields⟩ := List.mem_map.mp image
  obtain ⟨pair, row, publicKey⟩ := prior original member
  refine ⟨pair, ?_, publicKey.trans (congrArg Prod.snd fields)⟩
  have handle : original.kemHandle = owner.kemHandle := congrArg Prod.fst fields
  rw [← handle]
  exact row

theorem valid_append (keys : List (MlKem768PublicKey × KemSK))
    (owners : RegistrationNativeBeaconFrontend.State source) (pair : MlKem768PublicKey × KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (prior : Valid keys owners)
    (handle : owner.kemHandle = keys.length) (publicKey : owner.kemPublic = pair.1) :
    Valid (keys ++ [pair]) (owners ++ [owner]) := by
  intro current present
  rcases List.mem_append.mp present with old | fresh
  · obtain ⟨stored, row, key⟩ := prior current old
    refine ⟨stored, ?_, key⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp row).1]
    exact row
  · have same : current = owner := List.mem_singleton.mp fresh
    subst current
    refine ⟨pair, ?_, publicKey.symm⟩
    rw [handle, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

theorem valid_append_map (keys : List (MlKem768PublicKey × KemSK))
    (before after : RegistrationNativeBeaconFrontend.State source) (pair : MlKem768PublicKey × KemSK)
    (prior : Valid keys before)
    (same : ownerHandles after = ownerHandles before ++ [(keys.length, pair.1)]) :
    Valid (keys ++ [pair]) after := by
  intro owner present
  have image : (owner.kemHandle, owner.kemPublic) ∈ ownerHandles before ++ [(keys.length, pair.1)] := by
    rw [← same]
    exact List.mem_map.mpr ⟨owner, present, rfl⟩
  rcases List.mem_append.mp image with old | fresh
  · obtain ⟨original, member, fields⟩ := List.mem_map.mp old
    have handle : original.kemHandle = owner.kemHandle := congrArg Prod.fst fields
    have key : original.kemPublic = owner.kemPublic := congrArg Prod.snd fields
    obtain ⟨stored, row, publicKey⟩ := prior original member
    refine ⟨stored, ?_, publicKey.trans key⟩
    rw [← handle, List.getElem?_append_left (List.getElem?_eq_some_iff.mp row).1]
    exact row
  · have fields := List.mem_singleton.mp fresh
    have handle : owner.kemHandle = keys.length := congrArg Prod.fst fields
    have key : owner.kemPublic = pair.1 := congrArg Prod.snd fields
    refine ⟨pair, ?_, key.symm⟩
    rw [handle, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.ownerHandles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.ownerHandles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.Valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.Valid
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_row
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_append
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_append_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_append_map

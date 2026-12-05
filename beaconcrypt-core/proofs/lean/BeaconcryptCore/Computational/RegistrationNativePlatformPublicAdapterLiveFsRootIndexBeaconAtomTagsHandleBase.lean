-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesFinish
/-! Ordered handle-prefix facts retain the same owner handle at every prior position, allowing public-key aliases. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
variable {source : RegistrationNativeMldsa.Source}
local notation "Owners" => RegistrationNativeBeaconFrontend.State source

def HandlePrefix (before after : Owners) : Prop :=
  before.map RegistrationNativeBeaconFrontend.Owner.kemHandle <+: after.map RegistrationNativeBeaconFrontend.Owner.kemHandle

theorem handles_refl (owners : Owners) : HandlePrefix owners owners := List.prefix_refl _

theorem handles_trans (first middle last : Owners) (earlier : HandlePrefix first middle) (later : HandlePrefix middle last) :
    HandlePrefix first last := earlier.trans later

theorem handles_equal (before after : Owners)
    (same : after.map RegistrationNativeBeaconFrontend.Owner.kemHandle = before.map RegistrationNativeBeaconFrontend.Owner.kemHandle) :
    HandlePrefix before after := by
  change before.map RegistrationNativeBeaconFrontend.Owner.kemHandle <+: after.map RegistrationNativeBeaconFrontend.Owner.kemHandle
  rw [same]

theorem handles_append (owners : Owners) (owner : RegistrationNativeBeaconFrontend.Owner source) : HandlePrefix owners (owners ++ [owner]) := by
  unfold HandlePrefix
  rw [List.map_append]
  exact List.prefix_append _ _

theorem handles_pair_metadata (before after : Owners)
    (same : after.map RegistrationNativeKemBirthInvariant.metadata = before.map RegistrationNativeKemBirthInvariant.metadata) :
    HandlePrefix before after := by
  apply handles_equal
  have projected := congrArg (List.map Prod.fst) same
  simpa only [List.map_map, Function.comp_def, RegistrationNativeKemBirthInvariant.metadata] using projected

theorem handles_full_metadata (before after : Owners)
    (same : after.map RegistrationNativeOwnerFields.metadata = before.map RegistrationNativeOwnerFields.metadata) :
    HandlePrefix before after := by
  apply handles_equal
  have projected := congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle) same
  simpa only [List.map_map, Function.comp_def, RegistrationNativeOwnerFields.metadata] using projected

theorem handles_lookup (before after : Owners) (preserved : HandlePrefix before after)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (found : before[index]? = some owner) :
    ∃ current, after[index]? = some current ∧ current.kemHandle = owner.kemHandle := by
  obtain ⟨tail, same⟩ := preserved
  have lookup : (after.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[index]? = some owner.kemHandle := by
    rw [← same, List.getElem?_append_left (by simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp found).1)]
    simp [found]
  simpa only [List.getElem?_map, Option.map_eq_some_iff] using lookup
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.HandlePrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.HandlePrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_equal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_pair_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_pair_metadata

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_full_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_full_metadata

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.handles_lookup

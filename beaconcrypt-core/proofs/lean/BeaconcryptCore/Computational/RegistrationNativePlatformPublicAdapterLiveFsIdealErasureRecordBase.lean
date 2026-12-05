-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordBeaconLineage
/-! Exact physical owner-table provenance through the literal record state updates. These local equations retain the original table while charging the actual primitive or platform coordinate; they are derived from defining data and supply no caller execution certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual physical owner table retained verbatim inside the viewed Server; frontend viewed completion fields are a separate coordinate. -/
def recordPhysicalOwners (before : SlotViewType n source P KemSK) :=
  before.1.1.1.world.world.owners

/-- The literal original KDF charge updates only primitive accounting. -/
theorem record_kdf_physical_owners (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (recordKdfViewedState before) = recordPhysicalOwners before := by
  rfl

/-- Original opening accounting installs only its returned primitive field, retaining the actual entering physical table. -/
theorem record_opening_physical_owners
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (recordOpeningViewedState input before) = recordPhysicalOwners before := by
  rfl

/-- Successful raw-seal bill conversion changes only the primitive coordinate at its SAME reached state. -/
theorem record_raw_seal_physical_owners (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (recordRawSealViewedState before) = recordPhysicalOwners before := by
  rfl

/-- Every named native call charge retains its SAME reached physical owner table. -/
theorem record_native_charge_physical_owners (kind : RawCtxMixedOwner.CallKind)
    (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (recordNativeViewedCharge kind before) = recordPhysicalOwners before := by
  rfl

/-- The original full record sealing update assigns only primitive accounting; its cache/hash/address helpers remain opaque. -/
theorem record_after_seal_physical_owners (material : Slot) (context : CtxRecordContext)
    (record : CtxRomRecord) (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (afterViewedRecordSeal material context record before) = recordPhysicalOwners before := by
  rfl

/-- Replacing the actual returned platform state retains every physical owner-table entry without assuming reservation or writer success. -/
theorem record_platform_physical_owners (after : P) (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (replaceViewedPlatform after before) = recordPhysicalOwners before := by
  rfl

/-- The actual derive query retains that table jointly with its SAME reply and complete charged state. -/
theorem record_derive_physical_owners_tag (chain : ChainH) (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (erasedRecordDerive chain).run before =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (erasedRecordDerive chain).run before := by
  simp only [erasedRecordDerive, StateT.run, Functor.map_map]
  rw [record_kdf_physical_owners]

/-- The actual optional material opening retains that table jointly with its SAME dependent reply and complete reached state. -/
theorem record_opening_physical_owners_tag {Kept : Type}
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (erasedRecordOpening (Kept := Kept) input).run before =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (erasedRecordOpening (Kept := Kept) input).run before := by
  simp only [erasedRecordOpening, StateT.run, Functor.map_map]
  rw [record_opening_physical_owners]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalOwners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_kdf_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_kdf_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_native_charge_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_native_charge_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_after_seal_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_after_seal_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners_tag


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalOwners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordState.owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_kdf_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordKdfViewedState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpeningViewedState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawSealViewedState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_native_charge_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordNativeViewedCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_after_seal_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.afterViewedRecordSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_platform_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedPlatform]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_kdf_physical_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordDerive]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOpening]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

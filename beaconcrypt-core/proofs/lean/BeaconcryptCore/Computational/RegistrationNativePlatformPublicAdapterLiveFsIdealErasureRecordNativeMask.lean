-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordGuard
/-! Public routing retains each frontend owner physical worldOwner through its view. Actual getNative and finishNative masks remain original state updates, with EACH stored read retaining its OWN saved before. -/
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
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}

/-- The actual public frontend index selects its retained physical worldOwner, distinct from that public index. -/
def recordViewedFrontendRoute (before : SlotViewType n source P KemSK) (publicOwner : Nat) : Option Nat :=
  (fun owner => owner.2.2.2.2.2.2.1) <$> before.1.1.2.1[publicOwner]?

/-- The ideal view preserves the actual optional public-index to physical-worldOwner lookup; no owner-equality or successful-lookup certificate is supplied. -/
theorem record_frontend_route_slot_view (direction : Direction) (position publicOwner : Nat)
    (before : State n source P KemSK) :
    recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner =
      (fun owner => owner.worldOwner) <$> before.1.1.beacons[publicOwner]? := by
  change (fun owner => owner.2.2.2.2.2.2.1) <$>
      (before.1.1.beacons.map (beaconOwnerView direction position before.1.1))[publicOwner]? = _
  rw [List.getElem?_map]
  cases before.1.1.beacons[publicOwner]? <;> rfl

/-- The actual public Native read installs its original mask while preserving provider, saved reads and root cache. -/
def recordMaskedNativeState (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

/-- Exact original getNative computation, with BOTH returned and installed Native equal to its actual mask. -/
theorem record_get_native_step (before : State n source P KemSK) :
    getNative.run before = pure (maskNative before.1.1, recordMaskedNativeState before) := by
  rfl

/-- Exact original finishNative publication masks the ACTUAL reached state of its work, never an entering-state replacement. -/
theorem record_finish_native_step {A : Type} (work : ServiceM n source P KemSK A)
    (before : State n source P KemSK) :
    (Component.finishNative work).run before =
      (fun result => (result.1, recordMaskedNativeState result.2)) <$> work.run before := by
  rfl

/-- The actual literal current Native mask transports through the slot view using the existing unconditional OWN mask law. -/
theorem record_slot_view_mask_native (direction : Direction) (position : Nat)
    (before : State n source P KemSK) :
    slotView direction position (recordMaskedNativeState before) =
      maskViewedSlot (source := source) (slotView direction position before) := by
  exact slotView_mask_current direction position before

/-- The original Native mask changes the retained physical server primitive, while the actual optional frontend route remains identical. -/
theorem record_viewed_frontend_route_mask (before : SlotViewType n source P KemSK) (publicOwner : Nat) :
    recordViewedFrontendRoute (source := source) (maskViewedSlot (source := source) before) publicOwner =
      recordViewedFrontendRoute (source := source) before publicOwner := by
  rfl

/-- The actual public Native read returns its real optional route and installs its real masked state, including missing public owners. -/
theorem record_get_native_routed_view (direction : Direction) (position publicOwner : Nat)
    (before : State n source P KemSK) :
    (fun result => ((fun owner => owner.worldOwner) <$> result.1.beacons[publicOwner]?,
      slotView direction position result.2)) <$> getNative.run before =
    pure (recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner,
      maskViewedSlot (source := source) (slotView direction position before)) := by
  rw [record_get_native_step]
  simp only [LawfulMonad.map_pure']
  exact congrArg pure (Prod.ext
    (record_frontend_route_slot_view direction position publicOwner before).symm
    (record_slot_view_mask_native direction position before))

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedFrontendRoute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedFrontendRoute
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frontend_route_slot_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frontend_route_slot_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordMaskedNativeState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordMaskedNativeState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_get_native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_get_native_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finish_native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finish_native_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_viewed_frontend_route_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_viewed_frontend_route_mask
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_get_native_routed_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_get_native_routed_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frontend_route_slot_view includes [
  List.getElem?_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordMaskedNativeState includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_mask_current]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_get_native_routed_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_get_native_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frontend_route_slot_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

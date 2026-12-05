-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRead
/-! Local native state transport for concrete low commands. Equal physical owner tables are a pointwise input-state equality here; each actual command must establish its own operational case internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native)

/-- The exact original stored server carrier. -/
abbrev NativeServerType (n : Nat) (source : RegistrationNativeMldsa.Source) :=
  ViewType (fun before : Native n source Unit => before.server)

/-- Replace the retained server while preserving all other projected Native fields. -/
def replaceViewedServer {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (after : NativeServerType n source) (before : NativeViewType n source P) : NativeViewType n source P :=
  (after, before.2.1, before.2.2.1, before.2.2.2.1, before.2.2.2.2)

/-- A single server-coordinate update preserves the mask when its actual physical owner table is the same. -/
theorem nativeView_server_update {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (after : NativeServerType n source)
    (owners : after.world.world.owners = before.server.world.world.owners) :
    nativeView direction position {before with server := after} =
      replaceViewedServer (source := source) after (nativeView direction position before) := by
  have same_owner : beaconOwnerView direction position {before with server := after} =
      beaconOwnerView direction position before := by
    funext owner
    simp only [beaconOwnerView, eraseCompletedFor, owners]
  simp only [nativeView, replaceViewedServer, same_owner]

/-- The actual observation-list and slot-state carrier at typed command boundaries. -/
abbrev ObservedSlotState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK

/-- Retain the complete actual observation list beside the full projected slot state. -/
def observedSlotView {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : ObservedSlotState n source P KemSK) :=
  (before.1, slotView direction position before.2)

/-- The concrete HMAC command returns its original value and retains the entire actual observed state. -/
theorem typed_hmac_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
    (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries cfg rootIndex exposed
          (.inr (.hmac key message))).run before =
      pure (cfg.setup.hmac.eval key message, observedSlotView direction position before) := by
  change Prod.map id (observedSlotView direction position) <$>
      (pure (cfg.setup.hmac.eval key message, before) :
        OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec _) = _
  simp only [map_pure]
  rfl

/-- Explicit current uniform masking, retaining the actual provider, saved reads and cache. -/
def maskCurrentSlotState {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative before.1.1, before.1.2), before.2)

/-- A public finishNative pure computation has this exact full returned-state mask. -/
theorem finish_native_pure {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (value : A) (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative (pure value)).run before =
      pure (value, maskCurrentSlotState before) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative
  change _ <$> (pure (value, before) :
    OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec
      (A × RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)) = _
  rw [map_pure]
  rfl

/-- The same full returned state is masked after an arbitrary original service computation. -/
theorem finish_native_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceM n source P KemSK A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative work).run before =
      (fun result => (result.1, maskCurrentSlotState result.2)) <$> work.run before := rfl

/-- The exact runtime mask commutes with the full projected slot state. -/
theorem slotView_mask_current {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK) :
    slotView direction position (maskCurrentSlotState before) =
      maskViewedSlot (source := source) (slotView direction position before) := rfl

/-- Finishing transports the same joint reply/full-state map, without a caller frame condition. -/
theorem finish_native_map {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (direction : Direction) (position : Nat)
    (work : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceM n source P KemSK A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative work).run before =
      Prod.map id (maskViewedSlot (source := source)) <$>
        (Prod.map id (slotView direction position) <$> work.run before) := by
  rw [finish_native_run]
  simp only [Functor.map_map]
  rfl

#guard_full_output_values observedSlotView includes [slotView]
#guard_full_output_values maskCurrentSlotState includes [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.NativeServerType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.NativeServerType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedServer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_server_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_server_update
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ObservedSlotState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ObservedSlotState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observedSlotView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observedSlotView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskCurrentSlotState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskCurrentSlotState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_mask_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_mask_current
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_map

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedWork
/-! Actual typed bundle compiler joins retain the original optional byte conversions, ordered observations, whole reached state and replay. Existing component compiler equations supply all local restrictions internally. -/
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
variable {I : Type} {base : OracleSpec I}

/-- Literal observation lift of one erased component, retaining its SAME returned slot state. -/
theorem typed_erased_lift_step {A : Type}
    (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A)
    (before : ObservedViewType n source P KemSK) :
    (erasedLiftObserved work).run before =
      (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := by
  rfl

theorem typed_bundle_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : Nat) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.bundle owner)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.bundle owner))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inr (.bundle owner)) := by
  rw [typed_bundle_step]
  have joined := congrArg
    (fun work => (fun actual : (RustM (Option (alloc.vec.Vec U8)) × SlotViewType n source P KemSK) × _ =>
      ((typedBundleBytes actual.1.1, (before.1, actual.1.2)), actual.2)) <$> work)
    (bundled_compiled keep decode crypto cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer world stop direction position owner fits before.2 next replay)
  have mapped := StateT.run_map typedBundleBytes
    (erasedBundled (source := source) (n := n) (P := P) cfg.setup cfg.writer owner)
    (slotView direction position before.2)
  simp only [typedResultView, TypedReplyAt, erasedTypedWork, typedRetainedWork,
    record_lift_observed_step, typed_erased_lift_step, mapped, StateT.run_map, simulateQ_map, Functor.map_map,
    Prod.map, observedSlotView, id_eq] at joined ⊢
  exact joined

theorem typed_bundle_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : Nat) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.bundle owner)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.bundle owner))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inr (.bundle owner)) := by
  rw [typed_bundle_step]
  have joined := congrArg
    (fun work => (fun actual : (RustM (Option (alloc.vec.Vec U8)) × SlotViewType n source P KemSK) × _ =>
      ((typedBundleBytes actual.1.1, (before.1, actual.1.2)), actual.2)) <$> work)
    (bundled_compiled_stamped keep stamp respects decode crypto cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer world stop direction position owner fits before.2 next replay)
  have mapped := StateT.run_map typedBundleBytes
    (erasedBundled (source := source) (n := n) (P := P) cfg.setup cfg.writer owner)
    (slotView direction position before.2)
  simp only [typedResultView, TypedReplyAt, erasedTypedWork, typedRetainedWork,
    record_lift_observed_step, typed_erased_lift_step, mapped, StateT.run_map, simulateQ_map, Functor.map_map,
    Prod.map, observedSlotView, id_eq] at joined ⊢
  exact joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_lift_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_lift_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedCreateSafety
/-! The actual typed Create command retains its full reply, ordered observations, reached state and replay under both compilers, with its concrete query restrictions discharged internally. -/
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

theorem typed_create_view
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
      (Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before =
      (erasedLiftObserved
        (erasedCreate (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge
          edPin mlPin keyId direction position)).run (observedSlotView direction position before) := by
  change Prod.map id (observedSlotView direction position) <$>
    (Commands.liftObserved
      (BeaconCreate.create cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge edPin mlPin keyId)).run before = _
  rw [lifted_work_map, create_word_view]
  rfl

theorem typed_create_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.create edPin mlPin keyId)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inr (.create edPin mlPin keyId)) := by
  let work := (erasedLiftObserved (erasedCreate (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId direction position)).run
    (observedSlotView direction position before)
  have serviceSafe := (typed_lift_queries (erasedCreate (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId direction position)
    (observedSlotView direction position before)).2
      (typed_erased_create_queries cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId direction position (slotView direction position before.2))
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work serviceSafe
  have sourceView := typed_create_view cfg rootIndex exposed direction position edPin mlPin keyId before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_known_program_view keep fits decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  have first :
      Prod.map
        (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
          (.inr (.create edPin mlPin keyId))) (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay) := by
    simp only [typedResultView, TypedReplyAt, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

theorem typed_create_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.create edPin mlPin keyId)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inr (.create edPin mlPin keyId)) := by
  let work := (erasedLiftObserved (erasedCreate (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId direction position)).run
    (observedSlotView direction position before)
  have serviceSafe := (typed_lift_queries (erasedCreate (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId direction position)
    (observedSlotView direction position before)).2
      (typed_erased_create_queries cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId direction position (slotView direction position before.2))
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work serviceSafe
  have sourceView := typed_create_view cfg rootIndex exposed direction position edPin mlPin keyId before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_stamped_known_program_view keep fits stamp respects decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  have first :
      Prod.map
        (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
          (.inr (.create edPin mlPin keyId))) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay) := by
    simp only [typedResultView, TypedReplyAt, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lifted_work_map,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_word_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_create_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_create_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

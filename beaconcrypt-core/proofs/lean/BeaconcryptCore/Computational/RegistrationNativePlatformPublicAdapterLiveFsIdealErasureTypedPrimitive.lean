-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedSafety
/-! Coins and hash compile to the complete typed erased work with internally proved actual retained-query restrictions and SAME whole observed state and replay. -/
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

theorem typed_coins_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (coin : unifSpec.Domain) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inl coin))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inl coin)).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inl coin) := by
  let work := (erasedLiftObserved (erasedBeaconCoins (source := source) coin)).run
    (observedSlotView direction position before)
  have serviceSafe := (typed_lift_queries (erasedBeaconCoins (source := source) coin)
    (observedSlotView direction position before)).2
      (typed_erased_coins_queries coin (slotView direction position before.2))
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work serviceSafe
  have sourceView := congrFun (congrFun (typed_coins_view cfg rootIndex exposed direction position) coin) before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_known_program_view keep fits decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  have first :
      Prod.map
        (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
          (.inl coin)) (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((Commands.typedQueries cfg rootIndex exposed (.inl coin)).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay) := by
    simp only [typedResultView, TypedReplyAt, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

theorem typed_coins_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (coin : unifSpec.Domain) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inl coin))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inl coin)).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inl coin) := by
  let work := (erasedLiftObserved (erasedBeaconCoins (source := source) coin)).run
    (observedSlotView direction position before)
  have serviceSafe := (typed_lift_queries (erasedBeaconCoins (source := source) coin)
    (observedSlotView direction position before)).2
      (typed_erased_coins_queries coin (slotView direction position before.2))
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work serviceSafe
  have sourceView := congrFun (congrFun (typed_coins_view cfg rootIndex exposed direction position) coin) before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_stamped_known_program_view keep fits stamp respects decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  have first :
      Prod.map
        (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
          (.inl coin)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((Commands.typedQueries cfg rootIndex exposed (.inl coin)).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay) := by
    simp only [typedResultView, TypedReplyAt, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

theorem typed_hash_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (bytes : Pqxdh.Bytes) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.hash bytes)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.hash bytes))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inr (.hash bytes)) := by
  let work := (erasedLiftObserved (erasedHashWord (source := source) bytes)).run
    (observedSlotView direction position before)
  have serviceSafe := (typed_lift_queries (erasedHashWord (source := source) bytes)
    (observedSlotView direction position before)).2
      (typed_erased_hash_queries bytes (slotView direction position before.2))
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work serviceSafe
  have sourceView := typed_hash_view cfg rootIndex exposed direction position bytes before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_known_program_view keep fits decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  have first :
      Prod.map
        (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
          (.inr (.hash bytes))) (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((Commands.typedQueries cfg rootIndex exposed (.inr (.hash bytes))).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay) := by
    simp only [typedResultView, TypedReplyAt, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

theorem typed_hash_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (bytes : Pqxdh.Bytes) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.hash bytes)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.hash bytes))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inr (.hash bytes)) := by
  let work := (erasedLiftObserved (erasedHashWord (source := source) bytes)).run
    (observedSlotView direction position before)
  have serviceSafe := (typed_lift_queries (erasedHashWord (source := source) bytes)
    (observedSlotView direction position before)).2
      (typed_erased_hash_queries bytes (slotView direction position before.2))
  have safe := finish_evaluate_retained cfg.setup.source world stop direction position work serviceSafe
  have sourceView := typed_hash_view cfg rootIndex exposed direction position bytes before
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) program)).run (next, replay)) sourceView
  have compiled := retained_stamped_known_program_view keep fits stamp respects decode crypto
    (simulateQ (evaluateCells cfg.setup.source world stop direction position) work) safe (next, replay)
  have first :
      Prod.map
        (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
          (.inr (.hash bytes))) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((Commands.typedQueries cfg rootIndex exposed (.inr (.hash bytes))).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay) := by
    simp only [typedResultView, TypedReplyAt, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_coins_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_coins_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_hash_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_erased_hash_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

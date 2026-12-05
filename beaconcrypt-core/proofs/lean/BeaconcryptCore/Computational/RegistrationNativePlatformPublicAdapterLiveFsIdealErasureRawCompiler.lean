-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRawDispatch
/-! The actual raw Finish adapter compiles to its dependent erased reply model under both compilers. The original response parse and result wrapper retain the same reached-state suffix view, observed state and replay. -/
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

theorem raw_finish_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (wire : RegistrationNativeWire.Wire) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : Nat) (raw : Pqxdh.Bytes) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.finish owner raw)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
            (RegistrationNativeRawAdapter.adapter wire (.inr (.finish owner raw)))) before))).run (next, replay) =
      erasedRawTypedWork keep (erasedKnownReduction keep decode crypto) wire cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inr (.finish owner raw)) := by
  let sourceMap : RustM (Option Pqxdh.Bytes) →
      RegistrationNativeInterface.Spec.Range (.inr (.finish owner raw)) :=
    RegistrationNativeRawAdapter.resultOption
  have adapterStep :
      (simulateQ (Commands.typedQueries cfg rootIndex exposed)
        (RegistrationNativeRawAdapter.adapter wire (.inr (.finish owner raw)))).run before =
      Prod.map sourceMap id <$>
        (Commands.typedQueries cfg rootIndex exposed
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw)))).run before := by
    change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
      (sourceMap <$>
        (RegistrationNativeRawAdapter.TypedSpec.query
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) :
            OracleComp RegistrationNativeRawAdapter.TypedSpec _))).run before = _
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
    rfl
  let replyMap :
      TypedReplyAt Kept
        (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw)))
          (slotView direction position before.2))
        (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) →
      RawTypedReplyAt Kept
        (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (.finish owner raw))
          (slotView direction position before.2)) (.inr (.finish owner raw)) :=
    RegistrationNativeRawAdapter.resultOption
  have joined := congrArg
    (fun output => Prod.map (Prod.map replyMap id) id <$> output)
    (typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop
      (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) before next replay)
  rw [adapterStep, simulateQ_map, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [Functor.map_map] at joined
  dsimp only [sourceMap, replyMap, erasedRawTypedWork, Function.comp_def, Prod.map, id_eq] at joined ⊢
  simp only [raw_finish_result_map]
  dsimp only [Prod.map, id_eq]
  exact joined

theorem raw_finish_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (wire : RegistrationNativeWire.Wire) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : Nat) (raw : Pqxdh.Bytes) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.finish owner raw)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
            (RegistrationNativeRawAdapter.adapter wire (.inr (.finish owner raw)))) before))).run (next, replay) =
      erasedRawTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) wire cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inr (.finish owner raw)) := by
  let sourceMap : RustM (Option Pqxdh.Bytes) →
      RegistrationNativeInterface.Spec.Range (.inr (.finish owner raw)) :=
    RegistrationNativeRawAdapter.resultOption
  have adapterStep :
      (simulateQ (Commands.typedQueries cfg rootIndex exposed)
        (RegistrationNativeRawAdapter.adapter wire (.inr (.finish owner raw)))).run before =
      Prod.map sourceMap id <$>
        (Commands.typedQueries cfg rootIndex exposed
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw)))).run before := by
    change (simulateQ (Commands.typedQueries cfg rootIndex exposed)
      (sourceMap <$>
        (RegistrationNativeRawAdapter.TypedSpec.query
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) :
            OracleComp RegistrationNativeRawAdapter.TypedSpec _))).run before = _
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
    rfl
  let replyMap :
      TypedReplyAt Kept
        (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw)))
          (slotView direction position before.2))
        (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) →
      RawTypedReplyAt Kept
        (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead (.inr (.finish owner raw))
          (slotView direction position before.2)) (.inr (.finish owner raw)) :=
    RegistrationNativeRawAdapter.resultOption
  have joined := congrArg
    (fun output => Prod.map (Prod.map replyMap id) id <$> output)
    (typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop
      (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) before next replay)
  rw [adapterStep, simulateQ_map, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [Functor.map_map] at joined
  dsimp only [sourceMap, replyMap, erasedRawTypedWork, Function.comp_def, Prod.map, id_eq] at joined ⊢
  simp only [raw_finish_result_map]
  dsimp only [Prod.map, id_eq]
  exact joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_result_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_result_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

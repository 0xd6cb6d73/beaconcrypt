-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedObserved
/-! Build compilation independently quantifies the original source decoder and the outer reduction decoder. Existing source-view and actual retained-query laws discharge the transport internally, preserving the SAME whole result. -/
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

theorem build_separate_decoders_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (sourceDecode reductionDecode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction reductionDecode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Build.build kdf sourceDecode allocation credential reservePeer helper writer handle application).run before))).run (next, replay) =
      (simulateQ (erasedKnownReduction keep reductionDecode crypto) (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle application).run
            (slotView direction position before))))).run (next, replay.1, receiveView keep replay.2) := by
  let work := (erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer
    handle application).run (slotView direction position before)
  have safe := finish_evaluate_retained kdf world stop direction position work
    (erased_build_queries kdf sourceDecode allocation credential reservePeer helper writer handle application
      (slotView direction position before))
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction reductionDecode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) program)).run (next, replay))
    (build_view kdf sourceDecode allocation credential reservePeer helper writer direction position handle application before)
  have compiled := retained_known_program_view keep fits reductionDecode crypto
    (simulateQ (evaluateCells kdf world stop direction position) work) safe (next, replay)
  have first :
      Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction reductionDecode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((Build.build kdf sourceDecode allocation credential reservePeer helper writer handle application).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction reductionDecode crypto)
          (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, replay) := by
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

theorem build_separate_decoders_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (sourceDecode reductionDecode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp reductionDecode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Build.build kdf sourceDecode allocation credential reservePeer helper writer handle application).run before))).run (next, replay) =
      (simulateQ (erasedStampedKnownReduction keep stamp reductionDecode crypto) (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer handle application).run
            (slotView direction position before))))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  let work := (erasedBuild (source := source) kdf sourceDecode allocation credential reservePeer helper writer
    handle application).run (slotView direction position before)
  have safe := finish_evaluate_retained kdf world stop direction position work
    (erased_build_queries kdf sourceDecode allocation credential reservePeer helper writer handle application
      (slotView direction position before))
  have viewed := congrArg
    (fun program => Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp reductionDecode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) program)).run (next, replay))
    (build_view kdf sourceDecode allocation credential reservePeer helper writer direction position handle application before)
  have compiled := retained_stamped_known_program_view keep fits stamp respects reductionDecode crypto
    (simulateQ (evaluateCells kdf world stop direction position) work) safe (next, replay)
  have first :
      Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp reductionDecode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((Build.build kdf sourceDecode allocation credential reservePeer helper writer handle application).run before))).run (next, replay) =
      Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp reductionDecode crypto)
          (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, replay) := by
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at viewed ⊢
    exact viewed
  exact first.trans compiled

theorem typed_build_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (handle : Nat) (application : Option (Slice U8)) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.build handle application)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inr (.build handle application)) := by
  rw [typed_build_step]
  have joined := congrArg
    (fun work => (fun actual : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × SlotViewType n source P KemSK) × _ =>
      ((typedBuildBytes actual.1.1, (before.1, actual.1.2)), actual.2)) <$> work)
    (build_separate_decoders_compiled keep cfg.setup.source
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder decode cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer crypto world stop direction position fits handle application before.2 next replay)
  have mapped := StateT.run_map typedBuildBytes
    (erasedBuild (source := source) (n := n) (P := P) cfg.setup.source
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application)
    (slotView direction position before.2)
  simp only [typedResultView, TypedReplyAt, erasedTypedWork, typedRetainedWork,
    record_lift_observed_step, typed_erased_lift_step, mapped, StateT.run_map, simulateQ_map, Functor.map_map,
    Prod.map, observedSlotView, id_eq] at joined ⊢
  exact joined

theorem typed_build_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (handle : Nat) (application : Option (Slice U8)) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.build handle application)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inr (.build handle application)) := by
  rw [typed_build_step]
  have joined := congrArg
    (fun work => (fun actual : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × SlotViewType n source P KemSK) × _ =>
      ((typedBuildBytes actual.1.1, (before.1, actual.1.2)), actual.2)) <$> work)
    (build_separate_decoders_compiled_stamped keep stamp respects cfg.setup.source
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder decode cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer crypto world stop direction position fits handle application before.2 next replay)
  have mapped := StateT.run_map typedBuildBytes
    (erasedBuild (source := source) (n := n) (P := P) cfg.setup.source
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.allocation cfg.credential
      cfg.reservePeer cfg.helper cfg.writer handle application)
    (slotView direction position before.2)
  simp only [typedResultView, TypedReplyAt, erasedTypedWork, typedRetainedWork,
    record_lift_observed_step, typed_erased_lift_step, mapped, StateT.run_map, simulateQ_map, Functor.map_map,
    Prod.map, observedSlotView, id_eq] at joined ⊢
  exact joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_evaluate_retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.retained_stamped_known_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_separate_decoders_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

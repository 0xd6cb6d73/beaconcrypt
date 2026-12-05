-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordSendLineage
/-! Actual owner dispatch preserves its exact entering initial-receive lineage flag jointly with the full returned owner, reply, attempted frames and reached state. Rejection, rollback, send failure and actual opening publication remain the original computation. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}

/-- Actual raw admission and its internally computed finite receive preparation retain the entering owner kernel flag; no caller-selected prepared pair is supplied. -/
theorem record_raw_prepared_initial_class
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata) (before : SlotViewType n source P KemSK) :
    RecordStageLineage (recordRawPrepared kdf world direction position decode raw owner before).1
      (initialReceiveLineage owner.kernel) := by
  unfold recordRawPrepared
  split
  · rfl
  · cases decodeEq : decode raw with
    | none => rfl
    | some frame =>
      simp only
      split
      · exact record_prepared_entry_initial_chain kdf world direction position owner.kernel frame.sequence
          ⟨raw, frame, owner.associatedData⟩ before
      · rfl

/-- Original raw-owner publication keeps the exact actual prepared chain class together with the SAME owner fields, reply, Frames and reached view. -/
theorem record_erased_raw_receive_initial_tag {Kept : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (initialReceiveLineage result.1.1.2.kernel, result)) <$>
      erasedRecordRawReceive (Kept := Kept) kdf world direction position decode raw owner frames before =
    (fun result => (initialReceiveLineage owner.kernel, result)) <$>
      erasedRecordRawReceive (Kept := Kept) kdf world direction position decode raw owner frames before := by
  let prepared := recordRawPrepared (source := source) kdf world direction position decode raw owner before
  have law := record_erased_stage_initial_tag (Kept := Kept) prepared.1 (initialReceiveLineage owner.kernel)
    (record_raw_prepared_initial_class kdf world direction position decode raw owner before) frames prepared.2
  have mapped := congrArg (fun work =>
    (fun tagged => (tagged.1, ((recordOwnerPublish owner tagged.2.1.1, tagged.2.1.2), tagged.2.2))) <$> work) law
  simpa only [erasedRecordRawReceive, Functor.map_map, recordOwnerPublish] using mapped

/-- Empty and nonempty original send-owner branches retain the entering receive-chain flag, including every seal/writer outcome and the complete reached result. -/
theorem record_erased_send_owner_initial_tag
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (initialReceiveLineage result.1.1.2.kernel, result)) <$>
      erasedRecordSendOwner reserve sender plaintext owner frames before =
    (fun result => (initialReceiveLineage owner.kernel, result)) <$>
      erasedRecordSendOwner reserve sender plaintext owner frames before := by
  unfold erasedRecordSendOwner
  split
  · rfl
  · have law := record_erased_send_initial_tag
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve owner.kernel
      ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ frames before
    have mapped := congrArg (fun work =>
      (fun tagged => (tagged.1, (((tagged.2.1.1.2, {owner with kernel := tagged.2.1.1.1}),
        tagged.2.1.2), tagged.2.2))) <$> work) law
    simpa only [Functor.map_map] using mapped

/-- The actual input-indexed owner query computes its own raw preparation or send branch and preserves the flag jointly with its entire returned result. -/
theorem record_erased_owner_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (initialReceiveLineage result.1.1.2.kernel, result)) <$>
      erasedRecordOwnerQuery keep kdf world stop direction position reserve sender decode query owner frames before =
    (fun result => (initialReceiveLineage owner.kernel, result)) <$>
      erasedRecordOwnerQuery keep kdf world stop direction position reserve sender decode query owner frames before := by
  cases query with
  | inl plaintext =>
    have law := record_erased_send_owner_initial_tag reserve sender plaintext owner frames before
    have mapped := congrArg (fun work => simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position) work)) law
    simpa only [RecordOwnerReplyAt, recordOwnerArguments, erasedRecordOwnerQuery, simulateQ_map] using mapped
  | inr raw =>
    simpa only [RecordOwnerReplyAt, recordOwnerArguments, erasedRecordOwnerQuery] using
      (record_erased_raw_receive_initial_tag (Kept := Kept) kdf world direction position decode raw owner frames before)

/-- Compiler transport keeps the SAME whole owner result and returned replay jointly with its internally computed class flag. -/
theorem record_erased_owner_compiled_initial_tag {Kept R : Type} (keep : Pqxdh.Bytes → Kept)
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    (fun result => (initialReceiveLineage result.1.1.1.2.kernel, result)) <$>
      (simulateQ reduction (erasedRecordOwnerQuery keep kdf world stop direction position reserve
        sender decode query owner frames before)).run replay =
    (fun result => (initialReceiveLineage owner.kernel, result)) <$>
      (simulateQ reduction (erasedRecordOwnerQuery keep kdf world stop direction position reserve
        sender decode query owner frames before)).run replay := by
  have law := record_erased_owner_initial_tag keep kdf world stop direction position reserve sender
    decode query owner frames before
  have mapped := congrArg (fun work => StateT.run (simulateQ reduction work) replay) law
  have reassociated := congrArg (fun work =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$> work) mapped
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using reassociated

/-- The actual original complete owner handler computes its own branch and retains its exact entering flag jointly with every returned field and compiler state. -/
theorem record_owner_handler_compiled_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordOwnerArguments (source := source) kdf world direction position frameDecode query owner (slotView direction position before)
    (fun result => (initialReceiveLineage result.1.1.1.2.kernel, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.ownerHandler reserve sender frameDecode query).run owner).run frames).run before))).run (next, replay)
      ) =
    (fun result => (initialReceiveLineage owner.kernel, result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode query owner frames
          (slotView direction position before))).run (next, replay.1, receiveView keep replay.2)
      ) := by
  dsimp only
  rw [record_owner_handler_compiled keep direction position fits decode crypto kdf world stop reserve
    sender frameDecode query owner frames before next replay]
  exact record_erased_owner_compiled_initial_tag keep (erasedKnownReduction keep decode crypto)
    kdf world stop direction position reserve sender frameDecode query owner frames (slotView direction position before)
    (next, replay.1, receiveView keep replay.2)

/-- The actual original complete owner handler computes its own branch and retains its exact entering flag jointly with every returned field and compiler state. -/
theorem record_owner_handler_compiled_stamped_initial_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordOwnerArguments (source := source) kdf world direction position frameDecode query owner (slotView direction position before)
    (fun result => (initialReceiveLineage result.1.1.1.2.kernel, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.ownerHandler reserve sender frameDecode query).run owner).run frames).run before))).run (next, replay)
      ) =
    (fun result => (initialReceiveLineage owner.kernel, result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode query owner frames
          (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  dsimp only
  rw [record_owner_handler_compiled_stamped keep stamp respects direction position fits decode crypto kdf
    world stop reserve sender frameDecode query owner frames before next replay]
  exact record_erased_owner_compiled_initial_tag keep (erasedStampedKnownReduction keep stamp decode crypto)
    kdf world stop direction position reserve sender frameDecode query owner frames (slotView direction position before)
    (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_initial_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_initial_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_raw_receive_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_raw_receive_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_owner_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_owner_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped_initial_tag


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_initial_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_entry_initial_chain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_raw_receive_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_initial_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_stage_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_owner_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_raw_receive_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_owner_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

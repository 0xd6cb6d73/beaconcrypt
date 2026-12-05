-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordSend
/-! The actual raw record dispatcher computes its reply view from its own decoded valid frame and original receive preparation. Rejection, rollback, publication and raw-attempt accounting retain the same owner, frames and full charged local state. -/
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

/-- The actual raw publication updates only its reached kernel and raw-attempt counter, for any reply carrier. -/
def recordOwnerPublish {Reply : Type} (owner : Records.RecordOwner Metadata) (result : Kernel × Reply) :
    Reply × Records.RecordOwner Metadata :=
  (result.2, {owner with kernel := result.1, rawAttempts := owner.rawAttempts + 1})

/-- The original empty/decode/admission branches determine the actual receive preparation internally. -/
noncomputable def recordRawPrepared
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata) (before : SlotViewType n source P KemSK) :
    (Kernel ⊕ RawCtxInterpretedOpening.Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext) ×
      SlotViewType n source P KemSK :=
  if raw.isEmpty then (.inl owner.kernel, before) else
  match decode raw with
  | none => (.inl owner.kernel, before)
  | some frame =>
    if RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame then
      recordPreparedState kdf world direction position
        (RawCtxChainReceive.normalBegin owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩) before
    else (.inl owner.kernel, before)

/-- The kept raw receive publishes the SAME internally computed stage and increments the original raw-attempt counter even on rejection. -/
noncomputable def erasedRecordRawReceive {Kept : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    let prepared := recordRawPrepared kdf world direction position decode raw owner before
    OracleComp (ErasedKnownSpec Kept)
      (((RecordOpenResultAt Kept (recordStageArguments prepared.1) × Records.RecordOwner Metadata) ×
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × SlotViewType n source P KemSK) :=
  let prepared := recordRawPrepared kdf world direction position decode raw owner before
  (fun result => ((recordOwnerPublish owner result.1.1, result.1.2), result.2)) <$>
    (((erasedRecordStage (source := source) prepared.1).run frames).run prepared.2)

/-- Unfolding only the outer owner step keeps the literal nested Frames/Word receive program intact. -/
theorem record_raw_receive_owner_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata) :
    (RawCtxChainOwner.rawReceive (Records.ownerCalls (n := n) (source := source) (KemSK := KemSK) reserve) decode raw).run owner =
    (if raw.isEmpty then pure (RawCtxChainOwner.publish owner (owner.kernel, none)) else
      match decode raw with
      | none => pure (RawCtxChainOwner.publish owner (owner.kernel, none))
      | some frame =>
        if RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame then
          RawCtxChainOwner.publish owner <$>
            Records.receive owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩
        else pure (RawCtxChainOwner.publish owner (owner.kernel, none))) := by
  unfold RawCtxChainOwner.rawReceive Records.ownerCalls
  simp only [bind_pure_comp]
  rfl

/-- The actual raw receive computes its dynamic reply view from its OWN valid-frame preparation, preserving raw attempts/owner/ALL Frames/full charged state and replay/counters jointly. -/
theorem record_raw_receive_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let prepared := recordRawPrepared (source := source) kdf world direction position frameDecode raw owner (slotView direction position before)
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordOpenReplyViewAt keep (recordStageArguments prepared.1)) id) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((RawCtxChainOwner.rawReceive (Records.ownerCalls reserve) frameDecode raw).run owner).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordRawReceive kdf world direction position frameDecode raw owner frames (slotView direction position before))).run
      (next, replay.1, receiveView keep replay.2) := by
  dsimp only [erasedRecordRawReceive]
  generalize preparedEq : recordRawPrepared (source := source) kdf world direction position frameDecode raw owner
    (slotView direction position before) = prepared
  by_cases empty : raw.isEmpty
  · have current : prepared = (.inl owner.kernel, slotView direction position before) := by
      simpa [recordRawPrepared, empty] using preparedEq.symm
    clear preparedEq
    subst prepared
    simp [record_raw_receive_owner_step, empty, erasedRecordStage, recordStageArguments,
      recordOpenReplyViewAt, RawCtxChainOwner.publish, recordOwnerPublish, Prod.map]
  · cases decoded : frameDecode raw with
    | none =>
      have current : prepared = (.inl owner.kernel, slotView direction position before) := by
        simpa [recordRawPrepared, empty, decoded] using preparedEq.symm
      clear preparedEq
      subst prepared
      simp [record_raw_receive_owner_step, empty, decoded, erasedRecordStage, recordStageArguments,
        recordOpenReplyViewAt, RawCtxChainOwner.publish, recordOwnerPublish, Prod.map]
    | some frame =>
      by_cases admitted : RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame
      · have current : prepared = recordPreparedState (source := source) kdf world direction position
            (RawCtxChainReceive.normalBegin owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩)
            (slotView direction position before) := by
          simpa [recordRawPrepared, empty, decoded, admitted] using preparedEq.symm
        clear preparedEq
        subst prepared
        have law := record_receive_compiled keep direction position fits decode crypto kdf world stop
          owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩ frames before next replay
        have mapped := congrArg (Functor.map (fun result =>
          (((recordOwnerPublish owner result.1.1.1, result.1.1.2), result.1.2), result.2))) law
        simpa [record_raw_receive_owner_step, empty, decoded, admitted, StateT.run_map,
          simulateQ_map, Functor.map_map, Function.comp_def,
          Prod.map, RawCtxChainOwner.publish, recordOwnerPublish] using mapped
      · have current : prepared = (.inl owner.kernel, slotView direction position before) := by
          simpa [recordRawPrepared, empty, decoded, admitted] using preparedEq.symm
        clear preparedEq
        subst prepared
        simp [record_raw_receive_owner_step, empty, decoded, admitted, erasedRecordStage, recordStageArguments,
          recordOpenReplyViewAt, RawCtxChainOwner.publish, recordOwnerPublish, Prod.map]

/-- The actual raw receive computes its dynamic reply view from its OWN valid-frame preparation, preserving raw attempts/owner/ALL Frames/full charged state and approved stamp/replay/BOTH counters jointly. -/
theorem record_raw_receive_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let prepared := recordRawPrepared (source := source) kdf world direction position frameDecode raw owner (slotView direction position before)
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordOpenReplyViewAt keep (recordStageArguments prepared.1)) id) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((RawCtxChainOwner.rawReceive (Records.ownerCalls reserve) frameDecode raw).run owner).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordRawReceive kdf world direction position frameDecode raw owner frames (slotView direction position before))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only [erasedRecordRawReceive]
  generalize preparedEq : recordRawPrepared (source := source) kdf world direction position frameDecode raw owner
    (slotView direction position before) = prepared
  by_cases empty : raw.isEmpty
  · have current : prepared = (.inl owner.kernel, slotView direction position before) := by
      simpa [recordRawPrepared, empty] using preparedEq.symm
    clear preparedEq
    subst prepared
    simp [record_raw_receive_owner_step, empty, erasedRecordStage, recordStageArguments,
      recordOpenReplyViewAt, RawCtxChainOwner.publish, recordOwnerPublish, Prod.map]
  · cases decoded : frameDecode raw with
    | none =>
      have current : prepared = (.inl owner.kernel, slotView direction position before) := by
        simpa [recordRawPrepared, empty, decoded] using preparedEq.symm
      clear preparedEq
      subst prepared
      simp [record_raw_receive_owner_step, empty, decoded, erasedRecordStage, recordStageArguments,
        recordOpenReplyViewAt, RawCtxChainOwner.publish, recordOwnerPublish, Prod.map]
    | some frame =>
      by_cases admitted : RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame
      · have current : prepared = recordPreparedState (source := source) kdf world direction position
            (RawCtxChainReceive.normalBegin owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩)
            (slotView direction position before) := by
          simpa [recordRawPrepared, empty, decoded, admitted] using preparedEq.symm
        clear preparedEq
        subst prepared
        have law := record_receive_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
          owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩ frames before next replay
        have mapped := congrArg (Functor.map (fun result =>
          (((recordOwnerPublish owner result.1.1.1, result.1.1.2), result.1.2), result.2))) law
        simpa [record_raw_receive_owner_step, empty, decoded, admitted, StateT.run_map,
          simulateQ_map, Functor.map_map, Function.comp_def,
          Prod.map, RawCtxChainOwner.publish, recordOwnerPublish] using mapped
      · have current : prepared = (.inl owner.kernel, slotView direction position before) := by
          simpa [recordRawPrepared, empty, decoded, admitted] using preparedEq.symm
        clear preparedEq
        subst prepared
        simp [record_raw_receive_owner_step, empty, decoded, admitted, erasedRecordStage, recordStageArguments,
          recordOpenReplyViewAt, RawCtxChainOwner.publish, recordOwnerPublish, Prod.map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerPublish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerPublish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawPrepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawPrepared
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordRawReceive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordRawReceive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_owner_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_owner_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawPrepared includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPreparedState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordRawReceive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawPrepared,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordStage,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerPublish]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_owner_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_owner_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

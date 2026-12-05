-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordOwner
/-! The actual combined record owner handler selects its original send or raw-receive computation from the actual query. Its receive reply view is computed from that query and the same internally prepared receive stage, while owner, frames and full charged state remain joint. -/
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

/-- The actual input branch determines whether a receive argument exists; receive uses only its OWN computed raw preparation. -/
noncomputable def recordOwnerArguments
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (before : SlotViewType n source P KemSK) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match query with
  | .inl _ => none
  | .inr raw => recordStageArguments (recordRawPrepared (source := source) kdf world direction position decode raw owner before).1

/-- The actual query branch fixes its original encrypted-reply carrier or actual receive-dependent kept carrier. -/
def RecordOwnerReplyAt (Kept : Type)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    RawCtxMixedOwner.SourceSpec.Domain → Type
  | .inl _ => Option RawCtxSourceSend.Encrypted
  | .inr _ => RecordOpenResultAt Kept arguments

/-- The actual query keeps encrypted replies verbatim and maps received plaintext by the internally computed actual material. -/
def recordOwnerReplyViewAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    (query : RawCtxMixedOwner.SourceSpec.Domain) →
      RawCtxMixedOwner.SourceSpec.Range query → RecordOwnerReplyAt Kept arguments query
  | .inl _ => id
  | .inr _ => recordOpenReplyViewAt keep arguments

/-- The kept combined handler runs the SAME complete send or internally prepared raw receive chosen by its actual input query. -/
noncomputable def erasedRecordOwnerQuery {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (((RecordOwnerReplyAt Kept (recordOwnerArguments (source := source) kdf world direction position decode query owner before) query ×
          Records.RecordOwner Metadata) × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
        SlotViewType n source P KemSK) :=
  match query with
  | .inl plaintext =>
    simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        (erasedRecordSendOwner (source := source) reserve sender plaintext owner frames before))
  | .inr raw => erasedRecordRawReceive kdf world direction position decode raw owner frames before

/-- The COMPLETE actual Records.ownerHandler preserves its actual query-indexed reply/owner/ALL Frames/full charged state and replay/BOTH counters, with receive classification computed internally. -/
theorem record_owner_handler_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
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
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((Records.ownerHandler reserve sender frameDecode query).run owner).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode query owner frames
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  cases query with
  | inl plaintext =>
    simpa [Records.ownerHandler, RawCtxChainOwner.ownerImpl, recordOwnerArguments, RecordOwnerReplyAt, recordOwnerReplyViewAt,
      erasedRecordOwnerQuery, Prod.map] using record_send_owner_compiled keep direction position fits decode crypto kdf world stop
        reserve sender plaintext owner frames before next replay
  | inr raw =>
    simpa [Records.ownerHandler, RawCtxChainOwner.ownerImpl, recordOwnerArguments, RecordOwnerReplyAt, recordOwnerReplyViewAt,
      erasedRecordOwnerQuery] using record_raw_receive_compiled keep direction position fits decode crypto kdf world stop
        reserve frameDecode raw owner frames before next replay

/-- The COMPLETE actual Records.ownerHandler preserves its actual query-indexed reply/owner/ALL Frames/full charged state and approved stamp/replay/BOTH counters, with receive classification computed internally. -/
theorem record_owner_handler_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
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
    Prod.map
      (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((Records.ownerHandler reserve sender frameDecode query).run owner).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode query owner frames
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  cases query with
  | inl plaintext =>
    simpa [Records.ownerHandler, RawCtxChainOwner.ownerImpl, recordOwnerArguments, RecordOwnerReplyAt, recordOwnerReplyViewAt,
      erasedRecordOwnerQuery, Prod.map] using record_send_owner_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
        reserve sender plaintext owner frames before next replay
  | inr raw =>
    simpa [Records.ownerHandler, RawCtxChainOwner.ownerImpl, recordOwnerArguments, RecordOwnerReplyAt, recordOwnerReplyViewAt,
      erasedRecordOwnerQuery] using record_raw_receive_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
        reserve frameDecode raw owner frames before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordOwnerReplyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordOwnerReplyAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerReplyViewAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerReplyViewAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOwnerQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOwnerQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOwnerArguments includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordRawPrepared]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOwnerQuery includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSendOwner,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordRawReceive]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

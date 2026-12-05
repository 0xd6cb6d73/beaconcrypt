-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordReceive
/-! The same actually prepared opening keeps its original None rollback or successful cached/future kernel publication. The selected reply changes only its whole plaintext view, while known bytes, metadata, attempted frames and the complete reached local Word/P remain attached to that same continuation. -/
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
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening RawCtxMaterialInterpretation RawCtxChainInterpretation
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual getter chooses only the kept reply carrier; the original pending kernel publication remains literal. -/
noncomputable def erasedRecordNormalFinish {Kept : Type}
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext) :
    RecordOpenResultAt Kept (Records.recordArguments pending) →
      Kernel × RecordOpenResultAt Kept (Records.recordArguments pending) :=
  match Records.recordArguments pending with
  | none => RawCtxChainReceive.normalFinish pending
  | some _ => RawCtxChainReceive.normalFinish pending

/-- The SAME actual pending opening returns the identical rollback/published kernel and only maps its actual successful whole plaintext. -/
theorem record_normal_finish_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (reply : Option RawCtxWholeOwner.Decrypted) :
    Prod.map id (recordOpenReplyViewAt keep (Records.recordArguments pending))
      (RawCtxChainReceive.normalFinish pending reply) =
    erasedRecordNormalFinish pending (recordOpenReplyViewAt keep (Records.recordArguments pending) reply) := by
  unfold erasedRecordNormalFinish
  cases arguments : Records.recordArguments pending with
  | none => rfl
  | some input =>
    have same : RawCtxOwnerResult.mapReply (recordDecryptedView keep input.material) =
        Option.map (recordDecryptedView keep input.material) := by
      funext value
      cases value <;> rfl
    simpa only [recordOpenReplyViewAt, RecordOpenResultAt, same] using
      (record_normal_finish_return_map pending reply (recordDecryptedView keep input.material)).symm

/-- The kept continuation runs the same actual pending opening once and then its literal kernel publication. -/
noncomputable def erasedRecordPublication {Kept : Type}
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp (ErasedKnownSpec Kept)))
      (Kernel × RecordOpenResultAt Kept (Records.recordArguments pending)) :=
  erasedRecordNormalFinish pending <$> erasedRecordReceiveOpen pending

/-- The SAME actual opening and original publication jointly retain the exact kernel, whole selected reply, Frames and full reached local state. -/
theorem record_publication_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (Records.recordArguments pending))) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((RawCtxChainReceive.normalFinish pending <$> Records.receiveOpen pending).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (((erasedRecordPublication (source := source) pending).run frames).run (slotView direction position before))).run
        (next, replay.1, receiveView keep replay.2) := by
  have map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
      (post : A → B) (work : StateT S m A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have law := record_receive_open_compiled keep direction position fits decode crypto kdf world stop pending frames before next replay
  have mapped := congrArg (Functor.map (fun result =>
    (((erasedRecordNormalFinish pending result.1.1.1, result.1.1.2), result.1.2), result.2))) law
  simpa only [erasedRecordPublication, StateT.run, StateT.run_map, map_apply, simulateQ_map,
    Functor.map_map, Function.comp_def, Prod.map, Prod.map_apply, id_eq, ← record_normal_finish_view] using mapped

/-- The SAME actual opening/publication continuation retains the approved class stamp and BOTH original counters jointly. -/
theorem record_publication_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (Records.recordArguments pending))) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((RawCtxChainReceive.normalFinish pending <$> Records.receiveOpen pending).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (((erasedRecordPublication (source := source) pending).run frames).run (slotView direction position before))).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  have map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
      (post : A → B) (work : StateT S m A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have law := record_receive_open_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop pending frames before next replay
  have mapped := congrArg (Functor.map (fun result =>
    (((erasedRecordNormalFinish pending result.1.1.1, result.1.1.2), result.1.2), result.2))) law
  simpa only [erasedRecordPublication, StateT.run, StateT.run_map, map_apply, simulateQ_map,
    Functor.map_map, Function.comp_def, Prod.map, Prod.map_apply, id_eq, ← record_normal_finish_view] using mapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordNormalFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordNormalFinish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_return_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

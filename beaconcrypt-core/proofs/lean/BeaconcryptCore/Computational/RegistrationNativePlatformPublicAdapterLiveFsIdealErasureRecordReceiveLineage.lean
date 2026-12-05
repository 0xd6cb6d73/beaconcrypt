-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordFinishLineage
/-! The exact internally prepared receive stage retains its entering chain class jointly with the full returned reply, frames, charged state and compiler replay. Class tags describe the same computation; no independently supported result or caller stability certificate is supplied. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The kept reply carrier leaves the original normal finish generic in its payload, so the actual prepared chain class is unchanged for every kept reply. -/
theorem record_erased_normal_finish_initial_chain {Kept : Type}
    (pending : Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext) (flag : Bool)
    (held : RecordOpeningLineage pending flag)
    (reply : RecordOpenResultAt Kept (Records.recordArguments pending)) :
    initialReceiveLineage (erasedRecordNormalFinish pending reply).1 = flag := by
  unfold erasedRecordNormalFinish
  generalize Records.recordArguments pending = arguments at reply ⊢
  cases arguments <;> exact record_normal_finish_initial_chain pending _ flag held

/-- Adding the receive-chain class to the SAME whole kept stage result yields the internally maintained flag, retaining every reply/frame/state component jointly. -/
theorem record_erased_stage_initial_tag {Kept : Type}
    (stage : Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext) (flag : Bool)
    (held : RecordStageLineage stage flag)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (initialReceiveLineage result.1.1.1, result)) <$>
      (((erasedRecordStage (Kept := Kept) stage).run frames).run before) =
    (fun result => (flag, result)) <$>
      (((erasedRecordStage (Kept := Kept) stage).run frames).run before) := by
  cases stage with
  | inl rejected =>
    change (pure (initialReceiveLineage rejected, (((rejected, none), frames), before)) :
      OracleComp (ErasedKnownSpec Kept) _) = pure (flag, (((rejected, none), frames), before))
    rw [held]
  | inr pending =>
    change (fun result => (initialReceiveLineage result.1.1.1, result)) <$>
        StateT.run (StateT.run (erasedRecordNormalFinish pending <$>
          erasedRecordReceiveOpen (Kept := Kept) pending) frames) before =
      (fun result => (flag, result)) <$>
        StateT.run (StateT.run (erasedRecordNormalFinish pending <$>
          erasedRecordReceiveOpen (Kept := Kept) pending) frames) before
    simp only [StateT.run_map, Functor.map_map]
    congr 1
    funext result
    apply Prod.ext
    · exact record_erased_normal_finish_initial_chain pending flag held result.1.1
    · rfl

/-- Original finite preparation supplies the class flag internally before the kept continuation, with its SAME charged successor state and arbitrary entering frames. -/
theorem record_erased_prepared_initial_tag {Kept : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (entry : Kernel) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) before
    (fun result => (initialReceiveLineage result.1.1.1, result)) <$>
      (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2) =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2) := by
  exact record_erased_stage_initial_tag _ _
    (record_prepared_entry_initial_chain kdf world direction position entry target context before) frames _

/-- A compiler preserves the SAME tagged whole continuation result, including its returned replay state; no support witness is selected. -/
theorem record_erased_prepared_compiled_initial_tag {Kept R : Type}
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (entry : Kernel) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) before
    (fun result => (initialReceiveLineage result.1.1.1.1, result)) <$>
      (simulateQ reduction
        (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2)).run replay =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (simulateQ reduction
        (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2)).run replay := by
  have law := record_erased_prepared_initial_tag (Kept := Kept) kdf world direction position
    entry target context frames before
  have mapped := congrArg (fun work => StateT.run (simulateQ reduction work) replay) law
  have reassociated := congrArg (fun work =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$> work) mapped
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using reassociated

/-- The actual complete original receive and its internally computed dynamic reply view retain the entering chain class jointly with the full compiler result. -/
theorem record_receive_compiled_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before)
    (fun result => (initialReceiveLineage result.1.1.1.1, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments prepared.1))) id)
          (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.receive entry target context).run frames).run before))).run (next, replay)
      ) =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (((erasedRecordStage (source := source) prepared.1).run frames).run prepared.2)).run
          (next, replay.1, receiveView keep replay.2)
      ) := by
  dsimp only
  rw [record_receive_compiled keep direction position fits decode crypto kdf world stop entry target
    context frames before next replay]
  exact record_erased_prepared_compiled_initial_tag (erasedKnownReduction keep decode crypto)
    kdf world direction position entry target context frames (slotView direction position before)
    (next, replay.1, receiveView keep replay.2)

/-- The actual complete original receive and its internally computed dynamic reply view retain the entering chain class jointly with the full compiler result. -/
theorem record_receive_compiled_stamped_initial_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before)
    (fun result => (initialReceiveLineage result.1.1.1.1, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments prepared.1))) id)
          (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.receive entry target context).run frames).run before))).run (next, replay)
      ) =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (((erasedRecordStage (source := source) prepared.1).run frames).run prepared.2)).run
          (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  dsimp only
  rw [record_receive_compiled_stamped keep stamp respects direction position fits decode crypto kdf
    world stop entry target context frames before next replay]
  exact record_erased_prepared_compiled_initial_tag
    (erasedStampedKnownReduction keep stamp decode crypto) kdf world direction position entry target
    context frames (slotView direction position before)
    (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_normal_finish_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_normal_finish_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_stage_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_stage_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped_initial_tag


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_normal_finish_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_initial_chain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_stage_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_normal_finish_initial_chain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_stage_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_entry_initial_chain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_prepared_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPlan
/-! The exact original receive stage chooses its actual reply view and continuation internally. Rejection, rollback and successful publication retain the same kernel, attempted frames and complete charged local state. The preparation used for the final join is the same actual finite prefix, not an independently chosen execution or caller certificate. -/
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

/-- The literal original optional getter is computed from the actual prepared stage; rejection has no opening arguments. -/
noncomputable def recordStageArguments (stage : Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match stage with
  | .inl _ => none
  | .inr pending => Records.recordArguments pending

/-- The exact original post-preparation continuation preserves its original rejected kernel or opening/publication. -/
noncomputable def recordStageContinuation
    (stage : Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Kernel × Option RawCtxWholeOwner.Decrypted) :=
  match stage with
  | .inl rejected => pure (rejected, none)
  | .inr pending => RawCtxChainReceive.normalFinish pending <$> Records.receiveOpen pending

/-- The kept continuation follows the same actual stage and preserves the exact original kernel publication. -/
noncomputable def erasedRecordStage {Kept : Type}
    (stage : Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp (ErasedKnownSpec Kept)))
      (Kernel × RecordOpenResultAt Kept (recordStageArguments stage)) :=
  match stage with
  | .inl rejected => pure (rejected, none)
  | .inr pending => erasedRecordPublication pending

/-- The actual stage internally supplies its final selected-whole or known-verbatim reply view with the SAME original continuation/state. -/
theorem record_stage_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (stage : Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments stage))) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((recordStageContinuation stage).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (((erasedRecordStage (source := source) stage).run frames).run (slotView direction position before))).run
        (next, replay.1, receiveView keep replay.2) := by
  cases stage with
  | inl rejected =>
    simp only [recordStageContinuation, erasedRecordStage, recordStageArguments,
      recordOpenReplyViewAt, RecordOpenResultAt, StateT.run_pure, simulateQ_pure, map_pure]
    rfl
  | inr pending =>
    exact record_publication_compiled keep direction position fits decode crypto kdf world stop pending frames before next replay

/-- The SAME actual continuation also preserves the approved stamp, BOTH counters and full reached local state. -/
theorem record_stage_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (stage : Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments stage))) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((recordStageContinuation stage).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (((erasedRecordStage (source := source) stage).run frames).run (slotView direction position before))).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  cases stage with
  | inl rejected =>
    simp only [recordStageContinuation, erasedRecordStage, recordStageArguments,
      recordOpenReplyViewAt, RecordOpenResultAt, StateT.run_pure, simulateQ_pure, map_pure]
    rfl
  | inr pending =>
    exact record_publication_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop pending frames before next replay

/-- The whole literal receive binds its SAME original finite preparation to the actual stage continuation. -/
theorem record_receive_stage_bind (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext) :
    Records.receive (n := n) (source := source) (P := P) (KemSK := KemSK) entry target context = (do
      let prepared ← simulateQ Records.frameDerive
        (recordReceivePrepare (RawCtxChainReceive.normalBegin entry target context))
      recordStageContinuation prepared) := by
  rw [record_receive_split]
  congr 1

/-- Every original interpretation preserves that SAME receive bind, with the original complete prefix result and reached state as its continuation input. -/
theorem record_receive_compiled_split {R : Type} (reduction : QueryImpl Known.Spec (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (replay : R) :
    (simulateQ reduction
      (simulateQ (evaluateCells kdf world stop direction position)
        (((Records.receive entry target context).run frames).run before))).run replay = (do
      let prepared ← (simulateQ reduction
        (simulateQ (evaluateCells kdf world stop direction position)
          ((simulateQ Records.derive
            (recordReceivePrepare (RawCtxChainReceive.normalBegin entry target context))).run before))).run replay
      (simulateQ reduction
        (simulateQ (evaluateCells kdf world stop direction position)
          (((recordStageContinuation prepared.1.1).run frames).run prepared.1.2))).run prepared.2) := by
  rw [record_receive_stage_bind]
  simp only [StateT.run_bind, simulateQ_bind, record_prepare_frames_run, bind_map_left]

/-- A fixed mapped result constrains the SAME prefix's supported results internally before its continuation is joined. -/
theorem record_bind_fixed_result {I A B R : Type} {spec : OracleSpec I}
    (view : A → B) (work : OracleComp spec A) (value : B)
    (follow : A → OracleComp spec R) (tail : OracleComp spec R)
    (same : view <$> work = pure value)
    (joint : ∀ a ∈ support work, view a = value → follow a = tail) :
    work >>= follow = tail := by
  have const : work >>= follow = work >>= fun _ => tail := by
    apply OracleComp.bind_congr_of_forall_mem_support
    intro a supported
    apply joint a supported
    apply OracleComp.eq_of_mem_support_pure value
    rw [← same, support_map]
    exact Set.mem_image_of_mem view supported
  rw [const, ← bind_map_left view work (fun _ => tail), same, pure_bind]

/-- The complete SAME actual receive computes its final selected/known reply view from its original kernel/query and reached preparation, preserving all other returned coordinates jointly. -/
theorem record_receive_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before)
    Prod.map
      (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments prepared.1))) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.receive entry target context).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (((erasedRecordStage (source := source) prepared.1).run frames).run prepared.2)).run
        (next, replay.1, receiveView keep replay.2) := by
  dsimp only
  generalize planned : recordPreparedState (source := source) kdf world direction position
    (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before) = prepared
  rcases prepared with ⟨selected, after⟩
  rw [record_receive_compiled_split, map_bind]
  apply record_bind_fixed_result
    (view := Prod.map (Prod.map id (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))))
    (value := ((selected, after), (next, replay.1, receiveView keep replay.2)))
  · simpa only [planned] using record_prepared_compiled_exact keep direction position fits decode crypto kdf world stop
      (RawCtxChainReceive.normalBegin entry target context) before next replay
  · rintro ⟨⟨actual, state⟩, actualNext, actualReduction, actualReceive⟩ supported same
    have stageEq : actual = selected := congrArg (fun result => result.1.1) same
    cases stageEq
    have stateEq : slotView direction position state = after := congrArg (fun result => result.1.2) same
    have nextEq : actualNext = next := congrArg (fun result => result.2.1) same
    have reductionEq : actualReduction = replay.1 := congrArg (fun result => result.2.2.1) same
    have receiveEq : receiveView keep actualReceive = receiveView keep replay.2 :=
      congrArg (fun result => result.2.2.2) same
    simpa only [stateEq, nextEq, reductionEq, receiveEq] using
      record_stage_compiled keep direction position fits decode crypto kdf world stop selected frames state actualNext
        (actualReduction, actualReceive)

/-- The SAME complete actual receive also preserves the approved class stamp and BOTH original counters, with its final reply view derived internally. -/
theorem record_receive_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before)
    Prod.map
      (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments prepared.1))) id)
        (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.receive entry target context).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (((erasedRecordStage (source := source) prepared.1).run frames).run prepared.2)).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only
  generalize planned : recordPreparedState (source := source) kdf world direction position
    (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before) = prepared
  rcases prepared with ⟨selected, after⟩
  rw [record_receive_compiled_split, map_bind]
  apply record_bind_fixed_result
    (view := Prod.map (Prod.map id (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))))
    (value := ((selected, after), (next, replay.1, replay.2.1, receiveView keep replay.2.2)))
  · simpa only [planned] using record_prepared_compiled_exact_stamped keep stamp respects direction position fits decode crypto kdf world stop
      (RawCtxChainReceive.normalBegin entry target context) before next replay
  · rintro ⟨⟨actual, state⟩, actualNext, actualStamp, actualReduction, actualReceive⟩ supported same
    have stageEq : actual = selected := congrArg (fun result => result.1.1) same
    cases stageEq
    have stateEq : slotView direction position state = after := congrArg (fun result => result.1.2) same
    have nextEq : actualNext = next := congrArg (fun result => result.2.1) same
    have stampEq : actualStamp = replay.1 := congrArg (fun result => result.2.2.1) same
    have reductionEq : actualReduction = replay.2.1 := congrArg (fun result => result.2.2.2.1) same
    have receiveEq : receiveView keep actualReceive = receiveView keep replay.2.2 :=
      congrArg (fun result => result.2.2.2.2) same
    simpa only [stateEq, nextEq, stampEq, reductionEq, receiveEq] using
      record_stage_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop selected frames state actualNext
        (actualStamp, actualReduction, actualReceive)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordStageArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordStageArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordStageContinuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordStageContinuation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordStage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordStage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_stage_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_stage_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_split
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_bind_fixed_result' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_bind_fixed_result
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_compiled_stamped]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_stage_bind includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_split]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_split includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_stage_bind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepare_frames_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_bind_fixed_result]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiled_exact_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_bind_fixed_result]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

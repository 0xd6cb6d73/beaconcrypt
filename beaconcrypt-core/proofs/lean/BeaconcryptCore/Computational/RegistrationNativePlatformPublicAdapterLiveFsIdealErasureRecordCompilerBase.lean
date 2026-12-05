-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordSendBase
/-! Physical-table tags travel through the original query interpreters with the SAME full result and compiler replay. Concrete receive/send endpoints discharge local tag facts internally from the actual original computations. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- A local SAME-result tag equation passes through the actual query interpreter while retaining its SAME returned replay state. Concrete endpoints discharge the local equation internally. -/
theorem record_compiler_tag {I A T R : Type} {spec : OracleSpec I}
    (reduction : QueryImpl spec (StateT R ProbComp)) (work : OracleComp spec A)
    (tag : A → T) (fixed : T) (replay : R)
    (held : (fun actual => (tag actual, actual)) <$> work =
      (fun actual => (fixed, actual)) <$> work) :
    (fun result => (tag result.1, result)) <$> (simulateQ reduction work).run replay =
    (fun result => (fixed, result)) <$> (simulateQ reduction work).run replay := by
  have transported := congrArg (fun taggedWork =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ reduction taggedWork).run replay) held
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using transported

/-- Actual finite receive preparation and opening/publication retain their entering physical table jointly through any original known-query compiler and replay. -/
theorem record_prepared_compiler_physical_owners_tag {Kept R : Type}
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    let prepared := recordPreparedState kdf world direction position effect before
    (fun result => (recordPhysicalOwners (source := source) result.1.2, result)) <$>
      (simulateQ reduction (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2)).run replay =
    (fun result => (recordPhysicalOwners (source := source) before, result)) <$>
      (simulateQ reduction (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2)).run replay := by
  dsimp only
  let prepared := recordPreparedState kdf world direction position effect before
  exact record_compiler_tag reduction
    (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2)
    (fun actual => recordPhysicalOwners (source := source) actual.2)
    (recordPhysicalOwners (source := source) before) replay
    (record_prepared_stage_physical_owners_tag kdf world direction position effect frames before)

/-- Actual original send table provenance passes through the fixed cell and retained-known interpreters and the SAME final compiler replay. -/
theorem record_erased_send_compiler_physical_owners_tag {Kept R : Type} (keep : Pqxdh.Bytes → Kept)
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (direction : Direction) (position : Nat) (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    (fun result => (recordPhysicalOwners (source := source) result.1.2, result)) <$>
      (simulateQ reduction
        (simulateQ (retainedKnownQuery keep)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend decode reserve entry context).run frames).run before)))).run replay =
    (fun result => (recordPhysicalOwners (source := source) before, result)) <$>
      (simulateQ reduction
        (simulateQ (retainedKnownQuery keep)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend decode reserve entry context).run frames).run before)))).run replay := by
  have cells := congrArg (simulateQ (evaluateCells kdf world stop direction position))
    (record_send_physical_owners_tag decode reserve entry context frames before)
  simp only [simulateQ_map] at cells
  have retained := congrArg (simulateQ (retainedKnownQuery keep)) cells
  simp only [simulateQ_map] at retained
  exact record_compiler_tag reduction
    (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        (((erasedRecordSend decode reserve entry context).run frames).run before)))
    (fun actual => recordPhysicalOwners (source := source) actual.2)
    (recordPhysicalOwners (source := source) before) replay retained

/-- The actual complete original receive and its full reply/state/replay transport retain entering physical-table provenance internally. -/
theorem record_receive_compiled_physical_owners_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before)
    (fun result => (recordPhysicalOwners (source := source) result.1.2, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments prepared.1))) id)
          (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.receive entry target context).run frames).run before))).run (next, replay)
      ) =
    (fun result => (recordPhysicalOwners (source := source) (slotView direction position before), result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (((erasedRecordStage (source := source) prepared.1).run frames).run prepared.2)).run
          (next, replay.1, receiveView keep replay.2)
      ) := by
  dsimp only
  rw [record_receive_compiled keep direction position fits decode crypto kdf world stop entry target context frames before next replay]
  exact record_prepared_compiler_physical_owners_tag (erasedKnownReduction keep decode crypto)
    kdf world direction position (RawCtxChainReceive.normalBegin entry target context) frames
    (slotView direction position before) (next, replay.1, receiveView keep replay.2)

/-- The actual complete original receive and its full reply/state/replay transport retain entering physical-table provenance internally. -/
theorem record_receive_compiled_stamped_physical_owners_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let prepared := recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) (slotView direction position before)
    (fun result => (recordPhysicalOwners (source := source) result.1.2, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map id (recordOpenReplyViewAt keep (recordStageArguments prepared.1))) id)
          (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.receive entry target context).run frames).run before))).run (next, replay)
      ) =
    (fun result => (recordPhysicalOwners (source := source) (slotView direction position before), result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (((erasedRecordStage (source := source) prepared.1).run frames).run prepared.2)).run
          (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  dsimp only
  rw [record_receive_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop entry target context frames before next replay]
  exact record_prepared_compiler_physical_owners_tag (erasedStampedKnownReduction keep stamp decode crypto)
    kdf world direction position (RawCtxChainReceive.normalBegin entry target context) frames
    (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- The actual complete original send and its full reply/state/replay transport retain entering physical-table provenance internally. -/
theorem record_send_compiled_physical_owners_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    (fun result => (recordPhysicalOwners (source := source) result.1.2, result)) <$>
      (
      Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.send decode reserve entry context).run past).run before))).run (next, replay)
      ) =
    (fun result => (recordPhysicalOwners (source := source) (slotView direction position before), result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (simulateQ (retainedKnownQuery keep)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend (source := source) decode reserve entry context).run past).run (slotView direction position before))))).run
        (next, replay.1, receiveView keep replay.2)
      ) := by
  rw [record_send_compiled keep direction position fits decode crypto kdf world stop reserve entry context past before next replay]
  exact record_erased_send_compiler_physical_owners_tag keep (erasedKnownReduction keep decode crypto)
    direction position decode kdf world stop reserve entry context past
    (slotView direction position before) (next, replay.1, receiveView keep replay.2)

/-- The actual complete original send and its full reply/state/replay transport retain entering physical-table provenance internally. -/
theorem record_send_compiled_stamped_physical_owners_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    (fun result => (recordPhysicalOwners (source := source) result.1.2, result)) <$>
      (
      Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.send decode reserve entry context).run past).run before))).run (next, replay)
      ) =
    (fun result => (recordPhysicalOwners (source := source) (slotView direction position before), result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (simulateQ (retainedKnownQuery keep)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend (source := source) decode reserve entry context).run past).run (slotView direction position before))))).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  rw [record_send_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve entry context past before next replay]
  exact record_erased_send_compiler_physical_owners_tag keep (erasedStampedKnownReduction keep stamp decode crypto)
    direction position decode kdf world stop reserve entry context past
    (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_compiler_tag' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_compiler_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiler_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiler_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiler_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiler_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped_physical_owners_tag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_compiler_tag includes [
  simulateQ_map,
  StateT.run_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiler_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_compiler_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_stage_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiler_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_compiler_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiler_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_compiler_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiler_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiler_physical_owners_tag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

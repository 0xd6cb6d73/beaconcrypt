-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordWorld
/-! The ORIGINAL refusal guard uses the literal current physical shell. Refusal keeps the actual reply/SAME guard-before; acceptance executes the SAME four-command dispatch. Both compilers retain full state and actual replay without a caller guard certificate. -/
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

/-- Exact original refusal guard, preserving its actual pure reply and SAME entering guard state. -/
theorem record_guarded_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    (Records.guardedRecordWord reserve route frameDecode query).run before =
      (match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
        (Records.recordShell before.1.1.server.world.world) with
      | some reply => pure (reply, before)
      | none => (Records.recordWorldQuery reserve route frameDecode query).run before) := by
  rfl

/-- The erased guard evaluates the ORIGINAL refusal over the actual retained physical shell and actual query. -/
noncomputable def erasedRecordGuarded {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordWorldReplyAt Kept (recordWorldArguments (source := source) kdf world direction position route frameDecode query before)
        query × SlotViewType n source P KemSK) :=
  match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (Records.recordShell before.1.1.1.world.world) with
  | some reply => pure (recordWorldReplyViewAt keep
      (recordWorldArguments (source := source) kdf world direction position route frameDecode query before) query reply, before)
  | none => erasedRecordWorld (source := source) keep kdf world stop direction position reserve route frameDecode query before

/-- The original guarded physical Records ordinary compiler handles actual refusal/acceptance internally, with existing final conditions only. -/
theorem record_guarded_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.guardedRecordWord reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordGuarded (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  dsimp only
  rw [record_guarded_step]
  unfold erasedRecordGuarded
  change _ = (simulateQ (erasedKnownReduction keep decode crypto)
    (match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
      (Records.recordShell before.1.1.server.world.world) with
    | some reply => pure (recordWorldReplyViewAt keep
        (recordWorldArguments (source := source) kdf world direction position route frameDecode query
          (slotView direction position before)) query reply, slotView direction position before)
    | none => erasedRecordWorld (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2)
  cases refusal : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
      (Records.recordShell before.1.1.server.world.world) with
  | none =>
    exact record_world_compiled keep direction position fits decode crypto kdf world stop
        reserve route frameDecode query before next replay
  | some reply =>
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure', Prod.map, id_eq]

/-- The original guarded physical Records stamped compiler handles actual refusal/acceptance internally, with existing final conditions only. -/
theorem record_guarded_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.guardedRecordWord reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordGuarded (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only
  rw [record_guarded_step]
  unfold erasedRecordGuarded
  change _ = (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
    (match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
      (Records.recordShell before.1.1.server.world.world) with
    | some reply => pure (recordWorldReplyViewAt keep
        (recordWorldArguments (source := source) kdf world direction position route frameDecode query
          (slotView direction position before)) query reply, slotView direction position before)
    | none => erasedRecordWorld (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2)
  cases refusal : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
      (Records.recordShell before.1.1.server.world.world) with
  | none =>
    exact record_world_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop
        reserve route frameDecode query before next replay
  | some reply =>
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure', Prod.map, id_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordGuarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordGuarded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordGuarded includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordWorld,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldReplyViewAt,
  BeaconcryptCore.Computational.CborRecordWorldClient.refusal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

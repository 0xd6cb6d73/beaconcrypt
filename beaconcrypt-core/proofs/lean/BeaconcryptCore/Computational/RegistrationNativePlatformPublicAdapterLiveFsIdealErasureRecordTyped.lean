-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordRouting
/-! The original typed Records lift retains its entering ordered observations and the SAME reached Records state, reply, charge and replay. -/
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

/-- Exact defining equation of the ORIGINAL observation lift, retaining entering observations and actual reached state. -/
theorem record_lift_observed_step {A : Type} (work : ServiceM n source P KemSK A)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    (Commands.liftObserved work).run before =
      (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := by
  rfl

/-- The actual observation lift keeps the SAME entering observations and actual reached Records view. -/
noncomputable def erasedRecordObserved {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordWorldReplyAt Kept (recordPublicArguments (source := source) kdf world direction position route frameDecode query before.2)
        query × (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK)) :=
  (fun result => (result.1, (before.1, result.2))) <$>
    erasedRecordPublic (source := source) keep kdf world stop direction position reserve route frameDecode query before.2

/-- The ORIGINAL liftObserved wrapper preserves ordered observations and SAME complete public Records result through the ordinary compiler. -/
theorem record_public_observed_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordPublicArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before.2)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (Prod.map id (slotView direction position)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Commands.liftObserved (Records.recordQueries reserve route frameDecode query)).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordObserved (source := source) keep kdf world stop direction position reserve route frameDecode query
        (before.1, slotView direction position before.2))).run (next, replay.1, receiveView keep replay.2) := by
  dsimp only
  rw [record_lift_observed_step]
  simp only [erasedRecordObserved, simulateQ_map, StateT.run_map, Functor.map_map]
  have joined := congrArg (fun work =>
    (fun result => ((result.1.1, (before.1, result.1.2)), result.2)) <$> work)
    (record_public_compiled keep direction position fits decode crypto kdf world stop reserve route frameDecode query before.2 next replay)
  simp only [Functor.map_map] at joined
  exact joined

/-- The ORIGINAL liftObserved wrapper preserves ordered observations and SAME complete public Records result through the stamped compiler. -/
theorem record_public_observed_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordPublicArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before.2)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (Prod.map id (slotView direction position)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Commands.liftObserved (Records.recordQueries reserve route frameDecode query)).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordObserved (source := source) keep kdf world stop direction position reserve route frameDecode query
        (before.1, slotView direction position before.2))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only
  rw [record_lift_observed_step]
  simp only [erasedRecordObserved, simulateQ_map, StateT.run_map, Functor.map_map]
  have joined := congrArg (fun work =>
    (fun result => ((result.1.1, (before.1, result.1.2)), result.2)) <$> work)
    (record_public_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve route frameDecode query before.2 next replay)
  simp only [Functor.map_map] at joined
  exact joined

/-- The four ORIGINAL typed Records commands; serverSend keeps its exact key/plaintext argument order. -/
def recordTypedCommand : PqxdhRecordLiftInterface.RecordQuery → RegistrationNativeRawAdapter.TypedSpec.Domain
  | .inl (.inl (plaintext, key)) => .inr (.serverSend key plaintext)
  | .inl (.inr raw) => .inr (.serverRaw raw)
  | .inr (owner, .inl plaintext) => .inr (.beaconSend owner plaintext)
  | .inr (owner, .inr raw) => .inr (.beaconRaw owner raw)

/-- Actual typed Records replies retain the same internally computed public Records view. -/
noncomputable def recordTypedReplyViewAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    (query : PqxdhRecordLiftInterface.RecordQuery) →
      RegistrationNativeRawAdapter.TypedSpec.Range (recordTypedCommand query) → RecordWorldReplyAt Kept arguments query
  | .inl (.inl (plaintext, key)) => recordWorldReplyViewAt keep arguments (.inl (.inl (plaintext, key)))
  | .inl (.inr raw) => recordWorldReplyViewAt keep arguments (.inl (.inr raw))
  | .inr (owner, .inl plaintext) => recordWorldReplyViewAt keep arguments (.inr (owner, .inl plaintext))
  | .inr (owner, .inr raw) => recordWorldReplyViewAt keep arguments (.inr (owner, .inr raw))

/-- The four complete ORIGINAL typed Records commands through the ordinary compiler, with actual observations/state/reply jointly retained. -/
theorem record_typed_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordPublicArguments (source := source) kdf world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query
      (slotView direction position before.2)
    Prod.map
      (Prod.map (recordTypedReplyViewAt keep arguments query) (Prod.map id (slotView direction position)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (recordTypedCommand query)).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordObserved (source := source) keep kdf world stop direction position cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query
        (before.1, slotView direction position before.2))).run (next, replay.1, receiveView keep replay.2) := by
  cases query with
  | inl serverQuery =>
    cases serverQuery with
    | inl input =>
      rcases input with ⟨plaintext, key⟩
      exact record_public_observed_compiled keep direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inl (.inl (plaintext, key))) before next replay
    | inr raw =>
      exact record_public_observed_compiled keep direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inl (.inr raw)) before next replay
  | inr ownerQuery =>
    rcases ownerQuery with ⟨owner, ownerQuery⟩
    cases ownerQuery with
    | inl plaintext =>
      exact record_public_observed_compiled keep direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inl plaintext)) before next replay
    | inr raw =>
      exact record_public_observed_compiled keep direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inr raw)) before next replay

/-- The four complete ORIGINAL typed Records commands through the stamped compiler, with actual observations/state/reply jointly retained. -/
theorem record_typed_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordPublicArguments (source := source) kdf world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query
      (slotView direction position before.2)
    Prod.map
      (Prod.map (recordTypedReplyViewAt keep arguments query) (Prod.map id (slotView direction position)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (recordTypedCommand query)).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordObserved (source := source) keep kdf world stop direction position cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query
        (before.1, slotView direction position before.2))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  cases query with
  | inl serverQuery =>
    cases serverQuery with
    | inl input =>
      rcases input with ⟨plaintext, key⟩
      exact record_public_observed_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inl (.inl (plaintext, key))) before next replay
    | inr raw =>
      exact record_public_observed_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inl (.inr raw)) before next replay
  | inr ownerQuery =>
    rcases ownerQuery with ⟨owner, ownerQuery⟩
    cases ownerQuery with
    | inl plaintext =>
      exact record_public_observed_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inl plaintext)) before next replay
    | inr raw =>
      exact record_public_observed_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (.inr (owner, .inr raw)) before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_lift_observed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_lift_observed_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordObserved
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordTypedCommand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordTypedCommand
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordTypedReplyViewAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordTypedReplyViewAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_typed_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_typed_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_typed_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_typed_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordObserved includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublic]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_lift_observed_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_lift_observed_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled_stamped]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordTypedReplyViewAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordWorldReplyViewAt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_typed_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_typed_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_observed_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

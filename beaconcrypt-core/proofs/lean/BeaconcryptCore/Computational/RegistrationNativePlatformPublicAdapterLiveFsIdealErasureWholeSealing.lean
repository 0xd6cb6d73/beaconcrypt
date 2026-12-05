-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureWholeInitial
/-! The actual initial sealing action preserves one joint seal result and its full reached state through the original fallible record-writer continuation. -/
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

/-- LOCAL computed whole Pending fields supply metadata internally; the whole supplied plaintext determines the actual seal and SAME reached continuation. -/
theorem initial_sealing_whole_erased_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (leftPlain rightPlain : Slice U8)
    (whole : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain))
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedInitialSealing (source := source) decode writer left leftPlain before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedInitialSealing (source := source) decode writer right rightPlain before)) := by
  have fields := pending_whole_length_fields keep fits left right same
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at fields
  rcases fields with ⟨⟨candidate, binding, application⟩, kernel,
    ⟨plaintext, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩
  have context : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context left =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context right := by
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context,
      associatedData, sequence, sender]
  have sameWhole : materialPlaintextView keep right.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain) := by
    simpa only [material] using whole
  have sealed := record_seal_erased_congr keep kdf world stop direction position decode right.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context right)
    (TranscriptAuthParts.absSlice leftPlain) (TranscriptAuthParts.absSlice rightPlain) sameWhole before
  dsimp only [erasedInitialSealing]
  simp only [simulateQ_bind]
  rw [material, context, sealed]
  congr 1
  funext reply
  rcases reply with ⟨record, reached⟩
  cases record with
  | none => rfl
  | some record =>
    dsimp only
    rw [erased_initial_record_whole_congr (n := n) (source := source) (KemSK := KemSK)
      keep direction position fits writer left right same record]

/-- The actual word sealing action keeps reply and full reached Word/P jointly equal. -/
theorem initial_sealing_whole_joint_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (leftPlain rightPlain : Slice U8)
    (whole : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordSealing decode writer left leftPlain).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordSealing decode writer right rightPlain).run after)) := by
  rw [initial_sealing_view, initial_sealing_view, entering]
  exact initial_sealing_whole_erased_congr keep kdf world stop direction position fits decode writer
    left right same leftPlain rightPlain whole (slotView direction position after)

/-- The original ordinary compiler preserves the SAME complete sealing/continuation result and replay. -/
theorem initial_sealing_whole_compiled_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (leftPlain rightPlain : Slice U8)
    (whole : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordSealing decode writer left leftPlain).run before))).run (next, replay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordSealing decode writer right rightPlain).run after))).run (next, replay) := by
  rw [initial_sealing_compiled keep decode crypto kdf world stop direction position fits,
    initial_sealing_compiled keep decode crypto kdf world stop direction position fits, entering]
  rw [initial_sealing_whole_erased_congr keep kdf world stop direction position fits decode writer
    left right same leftPlain rightPlain whole (slotView direction position after)]

/-- The original stamped compiler retains the identical approved stamp, counters and full reached joint result. -/
theorem initial_sealing_whole_stamped_congr {K Kernel C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (same : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (leftPlain rightPlain : Slice U8)
    (whole : materialPlaintextView keep left.material (TranscriptAuthParts.absSlice leftPlain) =
      materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightPlain))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordSealing decode writer left leftPlain).run before))).run (next, replay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordSealing decode writer right rightPlain).run after))).run (next, replay) := by
  rw [initial_sealing_compiled_stamped keep stamp respects decode crypto kdf world stop direction position fits,
    initial_sealing_compiled_stamped keep stamp respects decode crypto kdf world stop direction position fits, entering]
  rw [initial_sealing_whole_erased_congr keep kdf world stop direction position fits decode writer
    left right same leftPlain rightPlain whole (slotView direction position after)]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_joint_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_compiled_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_compiled_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_stamped_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_stamped_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_seal_erased_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_initial_record_whole_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_joint_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_compiled_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_stamped_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

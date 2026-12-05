-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureWholeClient
/-! Actual initializer outputs from the SAME birth internally supply the computed whole Pending relation using the original registration prefix and metadata. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- The actual SAME-birth initializer outputs derive the computed whole Pending relation without keep(application) equality. -/
theorem initial_pending_whole_fields {K : Type} (keep : Pqxdh.Bytes → K)
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : leftInitial.candidate = rightInitial.candidate)
    (binding : leftInitial.binding = rightInitial.binding)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (leftActual : initialPending leftInitial born = .ok (.Ok left))
    (rightActual : initialPending rightInitial born = .ok (.Ok right))
    (whole : materialPlaintextView keep born.2
        (Pqxdh.LE64 leftInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice leftInitial.application) =
      materialPlaintextView keep born.2
        (Pqxdh.LE64 rightInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice rightInitial.application)) :
    pendingWholeFieldView keep left = pendingWholeFieldView keep right := by
  rcases born with ⟨program, material⟩
  rcases initial_pending_registration_exact leftInitial (program, material) with
    ⟨leftBound, leftBinding, leftBytes, leftNormal⟩
  rcases initial_pending_registration_exact rightInitial (program, material) with
    ⟨rightBound, rightBinding, rightBytes, rightNormal⟩
  have bounds : leftBound = rightBound := by
    rw [candidate] at leftBinding
    have equal := leftBinding.symm.trans rightBinding
    injection equal
  cases bounds
  rw [leftNormal] at leftActual
  rw [rightNormal] at rightActual
  cases program with
  | fail error => cases leftActual
  | div => cases leftActual
  | ok kernel =>
    injection leftActual with leftResult
    injection leftResult with leftShape
    injection rightActual with rightResult
    injection rightResult with rightShape
    cases leftShape
    cases rightShape
    have requestWhole : materialPlaintextView keep material
          (TranscriptAuthParts.absSlice (Std.Array.to_slice leftBound.bytes) ++ TranscriptAuthParts.absSlice leftInitial.application) =
        materialPlaintextView keep material
          (TranscriptAuthParts.absSlice (Std.Array.to_slice leftBound.bytes) ++ TranscriptAuthParts.absSlice rightInitial.application) := by
      change materialPlaintextView keep material
          (PqxdhRefinement.absBytes leftBound.bytes ++ TranscriptAuthParts.absSlice leftInitial.application) =
        materialPlaintextView keep material
          (PqxdhRefinement.absBytes leftBound.bytes ++ TranscriptAuthParts.absSlice rightInitial.application)
      rw [leftBytes]
      simpa only [candidate] using whole
    simp only [pendingWholeFieldView, initialPendingView, serverRecordView, frameContextView,
      RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, initialPlaintextView,
      candidate, binding, requestWhole]

/-- The actual initializer equations supply all local client facts internally on the SAME success branch. -/
theorem scheduled_whole_client_joint_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : leftInitial.candidate = rightInitial.candidate) (binding : leftInitial.binding = rightInitial.binding)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (leftActual : initialPending leftInitial born = .ok (.Ok left))
    (rightActual : initialPending rightInitial born = .ok (.Ok right))
    (whole : materialPlaintextView keep born.2
        (Pqxdh.LE64 leftInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice leftInitial.application) =
      materialPlaintextView keep born.2
        (Pqxdh.LE64 rightInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice rightInitial.application))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer right).run after)) := by
  exact initial_client_whole_joint_congr keep kdf world stop direction position fits decode allocation writer left right
    (initial_pending_whole_fields keep leftInitial rightInitial candidate binding born left right leftActual rightActual whole)
    before after entering

/-- The actual SAME-birth success equations supply the whole-input relation inside the ordinary compiler join. -/
theorem scheduled_whole_client_compiled_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : leftInitial.candidate = rightInitial.candidate) (binding : leftInitial.binding = rightInitial.binding)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (leftActual : initialPending leftInitial born = .ok (.Ok left))
    (rightActual : initialPending rightInitial born = .ok (.Ok right))
    (whole : materialPlaintextView keep born.2
        (Pqxdh.LE64 leftInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice leftInitial.application) =
      materialPlaintextView keep born.2
        (Pqxdh.LE64 rightInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice rightInitial.application))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordClient decode allocation writer left).run before))).run (next, replay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordClient decode allocation writer right).run after))).run (next, replay) := by
  exact initial_client_whole_compiled_congr keep decode crypto kdf world stop direction position fits allocation writer
    left right (initial_pending_whole_fields keep leftInitial rightInitial candidate binding born left right leftActual rightActual whole)
    before after entering next replay

/-- The actual SAME-birth success equations retain the identical approved stamp and full replay inside the stamped join. -/
theorem scheduled_whole_client_stamped_congr {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : leftInitial.candidate = rightInitial.candidate) (binding : leftInitial.binding = rightInitial.binding)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (leftActual : initialPending leftInitial born = .ok (.Ok left))
    (rightActual : initialPending rightInitial born = .ok (.Ok right))
    (whole : materialPlaintextView keep born.2
        (Pqxdh.LE64 leftInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice leftInitial.application) =
      materialPlaintextView keep born.2
        (Pqxdh.LE64 rightInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice rightInitial.application))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordClient decode allocation writer left).run before))).run (next, replay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Initial.wordClient decode allocation writer right).run after))).run (next, replay) := by
  exact initial_client_whole_stamped_congr keep stamp respects decode crypto kdf world stop direction position fits allocation writer
    left right (initial_pending_whole_fields keep leftInitial rightInitial candidate binding born left right leftActual rightActual whole)
    before after entering next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_joint_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_compiled_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_compiled_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_stamped_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_stamped_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_registration_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_joint_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_joint_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_compiled_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_compiled_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_whole_client_stamped_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_stamped_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_fields]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

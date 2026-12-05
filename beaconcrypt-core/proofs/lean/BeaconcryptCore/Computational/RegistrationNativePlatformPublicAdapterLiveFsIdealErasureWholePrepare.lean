-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureWholeSealing
/-! The actual fallible prefix preparation transports its one joint allocation result through every Rust branch and the complete original sealing continuation. -/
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

/-- LOCAL computed whole fields and ONE joint allocation view determine every actual preparation-reply branch. -/
theorem prepare_reply_whole_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (allocatedLeft allocatedRight : RustM (Option (alloc.vec.Vec U8)) × SlotViewType n source P KemSK)
    (same : Prod.map (joinedResultView (materialPlaintextView keep left.material)) id allocatedLeft =
      Prod.map (joinedResultView (materialPlaintextView keep right.material)) id allocatedRight) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedPrepareReply (source := source) decode writer left allocatedLeft)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (erasedPrepareReply (source := source) decode writer right allocatedRight)) := by
  have coordinates := pending_whole_length_fields keep fits left right fields
  simp only [initialPendingView, serverRecordView, frameContextView, Prod.mk.injEq] at coordinates
  rcases coordinates with ⟨⟨candidate, binding, application⟩, kernel,
    ⟨plaintext, samePrefix, associatedData, target, sender, encoding⟩, logical, sequence, material⟩
  have previous : left.state.candidate.previous_state = right.state.candidate.previous_state := by
    rw [candidate]
  rcases allocatedLeft with ⟨leftResult, leftState⟩
  rcases allocatedRight with ⟨rightResult, rightState⟩
  have states : leftState = rightState := congrArg Prod.snd same
  cases states
  have results : joinedResultView (materialPlaintextView keep left.material) leftResult =
      joinedResultView (materialPlaintextView keep right.material) rightResult := congrArg Prod.fst same
  rw [material] at results
  cases leftResult with
  | fail leftError =>
    cases rightResult with
    | fail rightError =>
      have errors : leftError = rightError := by injection results
      cases errors
      rfl
    | div => cases results
    | ok optional => cases optional <;> cases results
  | div =>
    cases rightResult with
    | fail error => cases results
    | div => rfl
    | ok optional => cases optional <;> cases results
  | ok leftOptional =>
    cases leftOptional with
    | none =>
      cases rightResult with
      | fail error => cases results
      | div => cases results
      | ok rightOptional =>
        cases rightOptional with
        | none => simp only [erasedPrepareReply, previous]
        | some bytes => cases results
    | some leftBytes =>
      cases rightResult with
      | fail error => cases results
      | div => cases results
      | ok rightOptional =>
        cases rightOptional with
        | none => cases results
        | some rightBytes =>
          have payload : materialPlaintextView keep right.material (TranscriptAuthParts.absSlice leftBytes) =
              materialPlaintextView keep right.material (TranscriptAuthParts.absSlice rightBytes) := by
            injection results with optionalSame
            injection optionalSame
          dsimp only [erasedPrepareReply]
          apply initial_sealing_whole_erased_congr keep kdf world stop direction position fits decode writer
            left right fields leftBytes rightBytes
          simpa only [material] using payload

/-- The actual fallible join supplies ONE joint allocation relation internally from its whole input. -/
theorem prefixed_prepare_whole_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (leftFirst leftSecond rightFirst rightSecond : Slice U8)
    (whole : joinedWhole (materialPlaintextView keep left.material) leftFirst leftSecond =
      joinedWhole (materialPlaintextView keep right.material) rightFirst rightSecond)
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (do let allocated ← (erasedPlatformWork (source := source)
            ((AdapterSealJoinBytes.join allocation leftFirst leftSecond).run)).run before
          erasedPrepareReply (source := source) decode writer left allocated)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (do let allocated ← (erasedPlatformWork (source := source)
            ((AdapterSealJoinBytes.join allocation rightFirst rightSecond).run)).run before
          erasedPrepareReply (source := source) decode writer right allocated)) := by
  have material : left.material = right.material :=
    congrArg (fun value => value.2.2.2.2.2) (pending_whole_length_fields keep fits left right fields)
  have commonWhole : joinedWhole (materialPlaintextView keep left.material) leftFirst leftSecond =
      joinedWhole (materialPlaintextView keep left.material) rightFirst rightSecond := by
    simpa only [← material] using whole
  have allocated := platform_join_kept_congr (materialPlaintextView keep left.material)
    (material_plaintext_fits keep fits left.material) allocation
    leftFirst leftSecond rightFirst rightSecond commonWhole before
  have interpreted := congrArg (fun work =>
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position) work)) allocated
  simp only [simulateQ_map] at interpreted
  simp only [simulateQ_bind]
  apply bind_joint_view_congr
    (Prod.map (joinedResultView (materialPlaintextView keep left.material)) id)
    (.ok none, before) _ _ interpreted
  intro a b same
  apply prepare_reply_whole_congr keep kdf world stop direction position fits decode writer left right fields a b
  simpa only [← material] using same

/-- The original Single/Prefixed preparation supplies the sealing relation from whole request views only. -/
theorem initial_prepare_whole_erased_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (leftPlain rightPlain : record_effects.SealPlaintextRequest)
    (whole : initialPlaintextView keep left.material leftPlain = initialPlaintextView keep right.material rightPlain)
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialPrepare (source := source) decode allocation writer left leftPlain).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialPrepare (source := source) decode allocation writer right rightPlain).run before)) := by
  cases leftPlain with
  | Single leftBytes =>
    cases rightPlain with
    | Single rightBytes =>
      exact initial_sealing_whole_erased_congr keep kdf world stop direction position fits decode writer
        left right fields leftBytes rightBytes (congrArg Prod.snd whole) before
    | Prefixed header application =>
      have impossible := congrArg Prod.fst whole
      cases impossible
  | Prefixed leftHeader leftApplication =>
    cases rightPlain with
    | Single bytes =>
      have impossible := congrArg Prod.fst whole
      cases impossible
    | Prefixed rightHeader rightApplication =>
      exact prefixed_prepare_whole_congr keep kdf world stop direction position fits decode allocation writer
        left right fields (Std.Array.to_slice leftHeader) leftApplication
        (Std.Array.to_slice rightHeader) rightApplication (congrArg Prod.snd whole) before

/-- The original client computes its own whole request and all actual preparation relations internally. -/
theorem initial_client_whole_erased_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (before : SlotViewType n source P KemSK) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialClient (source := source) decode allocation writer left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      ((erasedInitialClient (source := source) decode allocation writer right).run before)) := by
  have whole : initialPlaintextView keep left.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext left.context) =
      initialPlaintextView keep right.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext right.context) :=
    congrArg (fun value => value.2.2.1.1) fields
  exact initial_prepare_whole_erased_congr keep kdf world stop direction position fits decode allocation writer
    left right fields _ _ whole before

/-- The actual complete word client preserves one joint reply and full reached Word/P view across the fallible prefix. -/
theorem initial_client_whole_joint_congr {K Kernel : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (fields : pendingWholeFieldView keep left = pendingWholeFieldView keep right)
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer right).run after)) := by
  rw [initial_client_view, initial_client_view, entering]
  exact initial_client_whole_erased_congr keep kdf world stop direction position fits decode allocation writer
    left right fields (slotView direction position after)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prepare_reply_whole_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prepare_reply_whole_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixed_prepare_whole_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixed_prepare_whole_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_whole_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_whole_erased_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_erased_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_erased_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_joint_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prepare_reply_whole_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pending_whole_length_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixed_prepare_whole_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_join_kept_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bind_joint_view_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prepare_reply_whole_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_whole_erased_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.prefixed_prepare_whole_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_sealing_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_erased_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_prepare_whole_erased_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_joint_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_client_whole_erased_congr]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

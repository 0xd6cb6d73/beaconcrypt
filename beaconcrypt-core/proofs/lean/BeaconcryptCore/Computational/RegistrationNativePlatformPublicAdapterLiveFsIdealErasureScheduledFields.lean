-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialCongruence
/-! The actual two supplied initializer replies retain the original registration application, exact bound key-ID prefix and public context. These local source equations expose the SAME scheduled Pending; arbitrary independently supplied Pending objects gain no association. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- Both actual supplied resumes succeed with SAME source state/application and the exact registration prefix. -/
theorem selected_registration_fields (initial : RegistrationBoundKeySchedule.PublicInitial)
    (first : pqxdh.concrete.InitialRatchetKdfResponse) (second : ratchet.RatchetKdfResponse) :
    ∃ (bound : pqxdh.RegistrationKeyIdBinding) (record : registration.ServerRecordAead),
      pqxdh.registration_key_id_binding initial.candidate.key_id = .ok bound ∧
      PqxdhRefinement.absBytes bound.bytes = Pqxdh.LE64 initial.candidate.key_id.val ∧
      RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial) first second = .ok (.Ok record) ∧
      record.state = ⟨initial.candidate, initial.binding, initial.application⟩ ∧
      record.pending.seal.context =
        ⟨initial.application, .Some bound.bytes, initial.binding.associated_data,
          initial.candidate.key_id, initial.candidate.server_identity_key_id, .Raw⟩ ∧
      record.pending.seal.sequence.val = 1 := by
  obtain ⟨_kernel, bound, next, _kernelRun, boundRun, boundBytes, firstRun, state,
    _entry, context, sequence, _request, _input, _info⟩ :=
    RegistrationRecords.server_kdf_prefix_refines (RegistrationBoundKeySchedule.restore initial) first
  obtain ⟨record, secondRun, stateNext, contextNext, sequenceNext, _control⟩ :=
    RegistrationRecords.server_step_kdf_refines next second
  refine ⟨bound, record, boundRun, boundBytes, ?_, stateNext.trans state, ?_, ?_⟩
  · simp only [RegistrationSeedErasure.selected, firstRun, bind_tc_ok, secondRun]
  · exact contextNext.trans context
  · rw [sequenceNext]
    exact sequence

/-- The actual fixed-template initializer preserves every born-kernel failure/divergence and literal field copy. -/
theorem initial_pending_registration_shape (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot) :
    ∃ (bound : pqxdh.RegistrationKeyIdBinding) (record : registration.ServerRecordAead),
      pqxdh.registration_key_id_binding initial.candidate.key_id = .ok bound ∧
      PqxdhRefinement.absBytes bound.bytes = Pqxdh.LE64 initial.candidate.key_id.val ∧
      record.state = ⟨initial.candidate, initial.binding, initial.application⟩ ∧
      record.pending.seal.context =
        ⟨initial.application, .Some bound.bytes, initial.binding.associated_data,
          initial.candidate.key_id, initial.candidate.server_identity_key_id, .Raw⟩ ∧
      record.pending.seal.sequence.val = 1 ∧
      initialPending initial born = (do
        let kernel ← born.1
        pure (.Ok ⟨record.state, kernel, record.pending.seal.context,
          record.pending.seal.logical, record.pending.seal.sequence, born.2⟩)) := by
  let first : pqxdh.concrete.InitialRatchetKdfResponse := RawCtxSelectedInitialConstructor.response64
    ((List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput) ++ (List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput))
  let second : ratchet.RatchetKdfResponse := RawCtxKdfRequestTable.fullResponse (List.Vector.replicate 76 0)
  obtain ⟨bound, record, boundRun, boundBytes, selectedRun, state, context, sequence⟩ :=
    selected_registration_fields initial first second
  refine ⟨bound, record, boundRun, boundBytes, state, context, sequence, ?_⟩
  unfold initialPending
  change ((do
    let result ← RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial) first second
    match result with
    | .Err control => pure (.Err control)
    | .Ok pending => do
        let kernel ← born.1
        pure (.Ok ⟨pending.state, kernel, pending.pending.seal.context,
          pending.pending.seal.logical, pending.pending.seal.sequence, born.2⟩)) : RustM
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel))) = _
  rw [selectedRun]
  rfl

/-- SAME actual successful initializer output retains its original application/context and born material. -/
theorem initial_pending_actual_fields (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (actual : initialPending initial born = .ok (.Ok value)) :
    ∃ bound : pqxdh.RegistrationKeyIdBinding,
      pqxdh.registration_key_id_binding initial.candidate.key_id = .ok bound ∧
      PqxdhRefinement.absBytes bound.bytes = Pqxdh.LE64 initial.candidate.key_id.val ∧
      value.state = ⟨initial.candidate, initial.binding, initial.application⟩ ∧
      value.context = ⟨initial.application, .Some bound.bytes, initial.binding.associated_data,
        initial.candidate.key_id, initial.candidate.server_identity_key_id, .Raw⟩ ∧
      value.sequence.val = 1 ∧ value.material = born.2 := by
  obtain ⟨bound, record, boundRun, boundBytes, state, context, sequence, run⟩ :=
    initial_pending_registration_shape initial born
  rw [run] at actual
  cases bornRun : born.1 with
  | fail error => rw [bornRun] at actual; contradiction
  | div => rw [bornRun] at actual; contradiction
  | ok kernel =>
    rw [bornRun] at actual
    have equal : (⟨record.state, kernel, record.pending.seal.context,
        record.pending.seal.logical, record.pending.seal.sequence, born.2⟩ :
        RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) = value :=
      core.result.Result.Ok.inj (RustM.ok.inj actual)
    subst value
    exact ⟨bound, boundRun, boundBytes, state, context, sequence, rfl⟩

/-- The actual whole seal input is the source key-ID prefix followed by that SAME original application. -/
theorem initial_pending_whole_input {K : Type} (keep : Pqxdh.Bytes → K)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (actual : initialPending initial born = .ok (.Ok value)) :
    initialPlaintextView keep value.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context) =
      (true, materialPlaintextView keep born.2
        (Pqxdh.LE64 initial.candidate.key_id.val ++ TranscriptAuthParts.absSlice initial.application)) := by
  obtain ⟨bound, _boundRun, boundBytes, _state, context, _sequence, material⟩ :=
    initial_pending_actual_fields initial born value actual
  rw [context, material]
  have prefixBytes : TranscriptAuthParts.absSlice (Std.Array.to_slice bound.bytes) =
      Pqxdh.LE64 initial.candidate.key_id.val := boundBytes
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, initialPlaintextView, prefixBytes]

/-- Actual source-created Pending objects obtain the whole-input relation from their original registration inputs. -/
theorem initial_pending_whole_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (leftBorn rightBorn : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (leftActual : initialPending leftInitial leftBorn = .ok (.Ok left))
    (rightActual : initialPending rightInitial rightBorn = .ok (.Ok right))
    (whole : materialPlaintextView keep leftBorn.2
        (Pqxdh.LE64 leftInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice leftInitial.application) =
      materialPlaintextView keep rightBorn.2
        (Pqxdh.LE64 rightInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice rightInitial.application)) :
    initialPlaintextView keep left.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext left.context) =
      initialPlaintextView keep right.material
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext right.context) := by
  rw [initial_pending_whole_input keep leftInitial leftBorn left leftActual,
    initial_pending_whole_input keep rightInitial rightBorn right rightActual, whole]

/-- The actual client consumes the SAME source-created Pending objects without an extra Pending input-view certificate. -/
theorem scheduled_client_joint_congr {K P KemSK : Type} {n : Nat} {source : RegistrationNativeMldsa.Source}
    (keep : Pqxdh.Bytes → K) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    {E : Type} (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (leftBorn rightBorn : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (leftActual : initialPending leftInitial leftBorn = .ok (.Ok left))
    (rightActual : initialPending rightInitial rightBorn = .ok (.Ok right))
    (fields : initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      initialPendingView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (whole : materialPlaintextView keep leftBorn.2
        (Pqxdh.LE64 leftInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice leftInitial.application) =
      materialPlaintextView keep rightBorn.2
        (Pqxdh.LE64 rightInitial.candidate.key_id.val ++ TranscriptAuthParts.absSlice rightInitial.application))
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer left).run before)) =
    simulateQ (retainedKnownQuery keep) (simulateQ (evaluateCells kdf world stop direction position)
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer right).run after)) :=
  initial_client_erased_joint_congr keep kdf world stop direction position fits decode allocation writer left right fields
    (initial_pending_whole_congr keep leftInitial rightInitial leftBorn rightBorn left right leftActual rightActual whole)
    before after entering

#guard_full_output_values initial_pending_registration_shape includes [selected_registration_fields]
#guard_full_output_values initial_pending_whole_input includes [initial_pending_actual_fields]
#guard_full_output_values scheduled_client_joint_congr includes [initial_pending_whole_congr, initial_client_erased_joint_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_client_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_client_joint_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_actual_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_actual_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_whole_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_registration_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_registration_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_registration_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_registration_shape
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureScheduledFields
/-! The literal fixed registration initializer exposes the complete public Pending shape, including its logical sequence-one key. Its actual original application fields can therefore be compared through the prescribed W1 view without a caller Pending-field certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- The actual fixed-template initializer has a complete sequence-one normal form, retaining every born-kernel branch. -/
theorem initial_pending_registration_exact (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot) :
    ∃ bound : pqxdh.RegistrationKeyIdBinding,
      pqxdh.registration_key_id_binding initial.candidate.key_id = .ok bound ∧
      absBytes bound.bytes = Pqxdh.LE64 initial.candidate.key_id.val ∧
      initialPending initial born = (do
        let kernel ← born.1
        pure (.Ok ⟨⟨initial.candidate, initial.binding, initial.application⟩, kernel,
          ⟨initial.application, .Some bound.bytes, initial.binding.associated_data,
            initial.candidate.key_id, initial.candidate.server_identity_key_id, .Raw⟩,
          ⟨1#u64, true⟩, 1#u64, born.2⟩)) := by
  obtain ⟨bound, boundRun, boundBytes⟩ := registration_key_id_binding_abs initial.candidate.key_id
  refine ⟨bound, boundRun, boundBytes, ?_⟩
  let first : pqxdh.concrete.InitialRatchetKdfResponse := RawCtxSelectedInitialConstructor.response64
    ((List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput) ++ (List.Vector.replicate 32 0 : PqxdhSecretInputKdf.RootOutput))
  let second : RatchetKdfResponse := RawCtxKdfRequestTable.fullResponse (List.Vector.replicate 76 0)
  obtain ⟨kernel, kernelRun, sendZero, _receiveZero, _cacheZero⟩ :=
    RegistrationRecords.initial_kernel_control_refines (RegistrationBoundKeySchedule.restore initial).pending first
  have nonmax : kernel.refined.control.send_sequence ≠ core.num.U64.MAX := by rw [sendZero]; decide
  obtain ⟨advanced, advanceRun, sendNext, _receive, _cache, sequence, logical⟩ :=
    ratchet.control.advance_send_ok kernel.refined.control nonmax
  have one : advanced.state.send_sequence = 1#u64 := by
    apply UScalar.eq_of_val_eq
    rw [sendNext, sendZero]
    rfl
  let context := RegistrationRecords.serverRecordContext (RegistrationBoundKeySchedule.restore initial) bound
  let pending : SendKdf record_effects.SealFrameContext := {
    entry := kernel, context, committed_control := advanced.state, logical := advanced.key,
    sequence := advanced.state.send_sequence,
    request := { input := kernel.refined.send_chain.bytes, info := ratchet.SYM_RATCHET_INFO } }
  have beginRun : begin_send kernel
      ⟨initial.application, .Some bound.bytes, initial.binding.associated_data,
        initial.candidate.key_id, initial.candidate.server_identity_key_id, .Raw⟩ = .ok (.SendKdfRequested pending) := by
    change begin_send kernel context = _
    simp only [begin_send, advanceRun, bind_tc_ok, sequence, logical,
      ratchet.control.SendKey.impl.sequence, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.U64.Insts.CoreCmpPartialEqU64, beq_self_eq_true, ratchet.control.RatchetState.impl.send_sequence,
      RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new, ite_true, pending]
  have contextRun : record_effects.SealFrameContext.registration initial.application
      initial.candidate.key_id initial.candidate.server_identity_key_id initial.binding.associated_data = .ok context := by
    simp only [record_effects.SealFrameContext.registration, boundRun, bind_tc_ok,
      pqxdh.RegistrationKeyIdBinding.as_bytes, context, RegistrationRecords.serverRecordContext,
      RegistrationBoundKeySchedule.restore]
  have recordRun : record_effects.begin_record_send kernel context = .ok (.KdfRequested ⟨pending⟩) := by
    obtain ⟨empty, emptyRun⟩ : ∃ result, core.slice.Slice.is_empty initial.application = .ok result := ⟨_, rfl⟩
    cases empty <;> simp only [record_effects.begin_record_send, context,
      RegistrationRecords.serverRecordContext, RegistrationBoundKeySchedule.restore, emptyRun,
      bind_tc_ok, Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_none,
      core.option.Option.is_some, Bool.true_eq_false, decide_false, beginRun]
  let next : registration.ServerInitialSeal :=
    ⟨⟨initial.candidate, initial.binding, initial.application⟩, ⟨pending⟩⟩
  have firstRun : (RegistrationBoundKeySchedule.restore initial).resume (.Some first) = .ok (.Ok next) := by
    simp only [registration.ServerInitialKdf.resume, pqxdh.server_abort_candidate,
      pqxdh.ServerRegistrationCandidate.impl.key_id, pqxdh.ServerRegistrationCandidate.impl.server_identity_key_id,
      session.CompletedRegistrationBinding.impl.associated_data, bind_tc_ok]
    rw [kernelRun]
    simp only [bind_tc_ok, contextRun, recordRun, next, RegistrationBoundKeySchedule.restore]
  let ready := RawCtxSourceSend.resumeSend pending second
  let record : registration.ServerRecordAead := ⟨next.state, ⟨ready⟩⟩
  have secondRun : next.resume (.Some second) = .ok (.Ok record) := by
    simp only [registration.ServerInitialSeal.resume, record_effects.RecordSendKdf.resume,
      next, RawCtxSourceSend.resumeSend_exact, bind_tc_ok, record, ready]
  obtain ⟨stepped, _stepRun, readyFields⟩ := RawCtxSourceSend.resumeSend_fields pending second
  unfold initialPending
  change ((do
    let result ← RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial) first second
    match result with
    | .Err control => pure (.Err control)
    | .Ok value => do
        let actualKernel ← born.1
        pure (.Ok ⟨value.state, actualKernel, value.pending.seal.context,
          value.pending.seal.logical, value.pending.seal.sequence, born.2⟩)) : RustM
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel))) = _
  simp only [RegistrationSeedErasure.selected, firstRun, bind_tc_ok, secondRun]
  simp only [record, next, ready, readyFields, pending, logical, one,
    context, RegistrationRecords.serverRecordContext, RegistrationBoundKeySchedule.restore]

/-- Actual initializer outputs derive their W1 fields from original public metadata and the original application view. -/
theorem initial_pending_fields_congr {L : Type} (project : Slice U8 → L)
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : leftInitial.candidate = rightInitial.candidate)
    (binding : leftInitial.binding = rightInitial.binding)
    (application : project leftInitial.application = project rightInitial.application)
    (born : RustM Kernel × RawCtxSelectedMessageKey.Slot)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (leftActual : initialPending leftInitial born = .ok (.Ok left))
    (rightActual : initialPending rightInitial born = .ok (.Ok right)) :
    initialPendingView project left = initialPendingView project right := by
  obtain ⟨leftBound, leftBoundRun, _leftBytes, leftRun⟩ := initial_pending_registration_exact leftInitial born
  obtain ⟨rightBound, rightBoundRun, _rightBytes, rightRun⟩ := initial_pending_registration_exact rightInitial born
  have sameCall : pqxdh.registration_key_id_binding leftInitial.candidate.key_id = .ok rightBound := by
    simpa only [candidate] using rightBoundRun
  have bound : leftBound = rightBound := RustM.ok.inj (leftBoundRun.symm.trans sameCall)
  subst rightBound
  rw [leftRun] at leftActual
  rw [rightRun] at rightActual
  cases bornRun : born.1 with
  | fail error => rw [bornRun] at leftActual; contradiction
  | div => rw [bornRun] at leftActual; contradiction
  | ok kernel =>
    rw [bornRun] at leftActual rightActual
    have leftEq := core.result.Result.Ok.inj (RustM.ok.inj leftActual)
    have rightEq := core.result.Result.Ok.inj (RustM.ok.inj rightActual)
    subst left
    subst right
    simp only [initialPendingView, serverRecordView, frameContextView, candidate, binding, application]

/-- The actual source-created client join internally supplies both W1 Pending fields and its WHOLE input association. -/
theorem scheduled_client_source_joint_congr {K P KemSK : Type} {n : Nat} {source : RegistrationNativeMldsa.Source}
    (keep : Pqxdh.Bytes → K) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position) (decode : RawDecoder)
    {E : Type} (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (leftInitial rightInitial : RegistrationBoundKeySchedule.PublicInitial)
    (candidate : leftInitial.candidate = rightInitial.candidate)
    (binding : leftInitial.binding = rightInitial.binding)
    (application : keep (TranscriptAuthParts.absSlice leftInitial.application) =
      keep (TranscriptAuthParts.absSlice rightInitial.application))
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
      (Prod.map id (slotView direction position) <$> (Initial.wordClient decode allocation writer right).run after)) :=
  scheduled_client_joint_congr keep kdf world stop direction position fits decode allocation writer
    leftInitial rightInitial born born left right leftActual rightActual
    (initial_pending_fields_congr (fun bytes => keep (TranscriptAuthParts.absSlice bytes))
      leftInitial rightInitial candidate binding application born left right leftActual rightActual)
    whole before after entering

#guard_full_output_values initial_pending_registration_exact includes [RegistrationRecords.initial_kernel_control_refines, ratchet.control.advance_send_ok, RawCtxSourceSend.resumeSend_fields]
#guard_full_output_values initial_pending_fields_congr includes [initial_pending_registration_exact]
#guard_full_output_values scheduled_client_source_joint_congr includes [initial_pending_fields_congr, scheduled_client_joint_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_fields_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_fields_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_client_source_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.scheduled_client_source_joint_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_registration_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_pending_registration_exact
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

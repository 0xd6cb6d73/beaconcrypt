-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost
/-! Actual supplied Server initializer/resume fields differ only in their two private application copies for equal-length challenges. This identifies the source Post relation before the random initial seal; no public-state equality or callback-level confidentiality premise is supplied. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
open BeaconcryptCore.Refinement.RegistrationRecords
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost (application)
open RegistrationNativePlatformPublicAdapterInitialPayloadServerPost (erase)

/-- The actual two supplied source resumes propagate equal-length application replacement only to the private Post fields. -/
theorem post_application (initial : RegistrationBoundKeySchedule.PublicInitial)
    (right : Slice U8) (same : initial.application.length = right.length)
    (nonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed) :
    RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post { initial with application := right } nonce seed =
      RegistrationPublicationKernelErasure.mapOk (fun post => application post right) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed := by
  let restored := RegistrationBoundKeySchedule.restore initial
  obtain ⟨bound, boundRun, _boundBytes⟩ := registration_key_id_binding_abs initial.candidate.key_id
  have firstContext : record_effects.SealFrameContext.registration initial.application initial.candidate.key_id
      initial.candidate.server_identity_key_id initial.binding.associated_data = .ok (serverRecordContext restored bound) := by
    simp [record_effects.SealFrameContext.registration, boundRun, pqxdh.RegistrationKeyIdBinding.as_bytes,
      serverRecordContext, restored, RegistrationBoundKeySchedule.restore]
  have secondContext : record_effects.SealFrameContext.registration right initial.candidate.key_id
      initial.candidate.server_identity_key_id initial.binding.associated_data =
        .ok { serverRecordContext restored bound with plaintext := right } := by
    simp [record_effects.SealFrameContext.registration, boundRun, pqxdh.RegistrationKeyIdBinding.as_bytes,
      serverRecordContext, restored, RegistrationBoundKeySchedule.restore]
  have sameEmpty : core.slice.Slice.is_empty initial.application = core.slice.Slice.is_empty right := by
    simp only [core.slice.Slice.is_empty,
      RegistrationNativePlatformPublicAdapterInitialPayloadSource.length_read_eq initial.application right same]
  have kernel := RegistrationSeedErasure.initial_kernel (RegistrationBoundKeySchedule.restore initial)
    (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero) rfl RegistrationBoundKeySchedule.zero seed.2
  change pqxdh.concrete.resume_initial_ratchet_kdf
    (PqxdhInitialRatchetComplementarity.serverPending (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero))
    (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2)) = _ at kernel
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post,
    RegistrationBoundKeySchedule.restore, RegistrationSeedErasure.selected, registration.ServerInitialKdf.resume,
    pqxdh.server_abort_candidate, kernel,
    pqxdh.ServerRegistrationCandidate.impl.key_id,
    pqxdh.ServerRegistrationCandidate.impl.server_identity_key_id, session.CompletedRegistrationBinding.impl.associated_data,
    firstContext, secondContext, bind_tc_ok]
  obtain ⟨empty, emptyRun⟩ : ∃ value, core.slice.Slice.is_empty right = .ok value := ⟨_, rfl⟩
  simp only [ConcreteRatchetKernel.from_counters, ratchet.refined.RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty, ratchet.refined.empty_material_slots,
    bind_tc_ok, record_effects.begin_record_send, serverRecordContext, restored, RegistrationBoundKeySchedule.restore,
    sameEmpty, emptyRun]
  cases empty
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_none, core.option.Option.is_some,
    bind_tc_ok, begin_send, ratchet.control.advance_send]
  all_goals simp only [ite_eq_right (by decide : 0#u64 ≠ core.num.U64.MAX),
    show (0#u64 + 1#u64 : RustM _) = .ok 1#u64 from rfl, bind_tc_ok, ratchet.control.SendKey.impl.sequence,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
    ratchet.control.RatchetState.impl.send_sequence, Bool.true_eq_false, decide_false,
    RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new, registration.ServerInitialSeal.resume,
    record_effects.RecordSendKdf.resume, SendKdf.resume, PqxdhRecordLiftSeed.response_step]
  all_goals simp only [erase, Post.ofPending, application]
  all_goals rfl

/-- The actual two source resumes retain the caller application and source-generated LE64 assigned-ID prefix. -/
theorem pending_context (initial : RegistrationBoundKeySchedule.PublicInitial)
    (material : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed) :
    ∃ header : Std.Array U8 8#usize,
      absBytes header = Pqxdh.LE64 initial.candidate.key_id.val ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed).state.application = initial.application ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed).pending.seal.context.plaintext = initial.application ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed).pending.seal.context.prefix = .Some header := by
  obtain ⟨kernel, bound, next, _kernel, _bound, boundBytes, first, state, _entry, context, _sequence, _request, _input, _info⟩ :=
    server_kdf_prefix_refines (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
  obtain ⟨selected, second, selectedState, selectedContext, _selectedSequence, _control⟩ :=
    server_step_kdf_refines next (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput material seed).1)
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected initial material seed
  simp only [RegistrationSeedErasure.selected, first, bind_tc_ok, second] at actual
  have selectedEq : selected = RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed :=
    core.result.Result.Ok.inj (RustM.ok.inj actual)
  rw [← selectedEq]
  refine ⟨bound.bytes, boundBytes, ?_, ?_, ?_⟩
  · rw [selectedState, state]; rfl
  · rw [selectedContext, context]; rfl
  · rw [selectedContext, context]; rfl

/-- The executable source Post is a literal successful capability with both private application fields and the actual assigned-ID prefix. -/
theorem post_context (initial : RegistrationBoundKeySchedule.PublicInitial)
    (nonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed) :
    ∃ (post : Post) (header : Std.Array U8 8#usize),
      RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed = .ok (.Ok post) ∧
      absBytes header = Pqxdh.LE64 initial.candidate.key_id.val ∧
      post.state.application = initial.application ∧ post.context.plaintext = initial.application ∧ post.context.prefix = .Some header := by
  let pending := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (RegistrationBoundKeySchedule.zero, nonce) seed
  have run := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_joined initial RegistrationBoundKeySchedule.zero nonce seed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected] at run
  change .ok (.Ok (Post.ofPending pending)) = RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed at run
  obtain ⟨header, bytes, state, plaintext, prefixed⟩ := pending_context initial (RegistrationBoundKeySchedule.zero, nonce) seed
  exact ⟨Post.ofPending pending, header, run.symm, bytes, state, plaintext, prefixed⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.post_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.post_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.pending_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.pending_context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.post_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.post_context

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder
import BeaconcryptCore.Computational.RegistrationSeedPublic
/-! The actual two supplied KDF resumes place the selected key only in the consumed material field. Removing that field gives the same source post-record capability for every key32 at the same nonce12 and seed64. This is the source-body factor needed before constructing the selected-key record client. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
open BeaconcryptCore.Refinement.RegistrationRecords
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)

def erase (result : RustM (core.result.Result registration.ServerRecordAead pqxdh.ServerState)) :
    RustM (core.result.Result Post pqxdh.ServerState) := do
  let reply ← result
  pure (match reply with | .Err previous => .Err previous | .Ok pending => .Ok (Post.ofPending pending))

private theorem material_assemble (key next : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) :
    PqxdhOrderedChainHybrids.material (RawCtxKdfRequestTable.assemble (key, next, nonce)) = (key, nonce) :=
  congrArg (fun parts => (parts.1, parts.2.2))
    (PqxdhProjectionCollisions.jointKdfStreamProjectionEquiv.apply_symm_apply (key, next, nonce))

/-- Actual first-record KDF resumes erase the selected key before all later allocation, hash, writer and signing work; no capability equality is supplied by the caller. -/
theorem post_key (initial : registration.ServerInitialKdf) (root : Std.Array U8 32#usize)
    (role : initial.pending = PqxdhInitialRatchetComplementarity.serverPending root)
    (first second : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed) :
    erase (RegistrationSeedErasure.selected initial
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (RawCtxKdfRequestTable.assemble (first, seed.1, nonce)))) =
    erase (RegistrationSeedErasure.selected initial
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (RawCtxKdfRequestTable.assemble (second, seed.1, nonce)))) := by
  obtain ⟨bound, boundRun, _boundBytes⟩ := registration_key_id_binding_abs initial.candidate.key_id
  have contextRun : record_effects.SealFrameContext.registration initial.application initial.candidate.key_id
      initial.candidate.server_identity_key_id initial.binding.associated_data = .ok (serverRecordContext initial bound) := by
    simp [record_effects.SealFrameContext.registration, boundRun, pqxdh.RegistrationKeyIdBinding.as_bytes, serverRecordContext]
  simp only [RegistrationSeedErasure.selected, registration.ServerInitialKdf.resume, pqxdh.server_abort_candidate,
    RegistrationSeedErasure.initial_kernel initial root role, pqxdh.ServerRegistrationCandidate.impl.key_id,
    pqxdh.ServerRegistrationCandidate.impl.server_identity_key_id, session.CompletedRegistrationBinding.impl.associated_data,
    contextRun, bind_tc_ok]
  obtain ⟨empty, emptyRun⟩ : ∃ result, core.slice.Slice.is_empty initial.application = .ok result := ⟨_, rfl⟩
  simp only [ConcreteRatchetKernel.from_counters, ratchet.refined.RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty, ratchet.refined.empty_material_slots,
    bind_tc_ok, record_effects.begin_record_send, serverRecordContext, emptyRun]
  cases empty
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_none, core.option.Option.is_some,
    bind_tc_ok, begin_send, ratchet.control.advance_send]
  all_goals simp only [ite_eq_right (by decide : 0#u64 ≠ core.num.U64.MAX),
    show (0#u64 + 1#u64 : RustM _) = .ok 1#u64 from rfl, bind_tc_ok, ratchet.control.SendKey.impl.sequence,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64, beq_self_eq_true,
    ratchet.control.RatchetState.impl.send_sequence, ite_true, RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new,
    registration.ServerInitialSeal.resume, record_effects.RecordSendKdf.resume, SendKdf.resume,
    PqxdhRecordLiftSeed.response_step, PqxdhRecordLiftSeed.assembled_next, material_assemble]
  all_goals simp only [Bool.true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind_tc_ok, erase, Post.ofPending]

noncomputable def pending (initial : RegistrationBoundKeySchedule.PublicInitial)
    (material : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed) : registration.ServerRecordAead :=
  (RegistrationBoundKeySchedule.factored_kernel initial material seed).choose

/-- The actual supplied resumes internally provide this concrete source capability; it is not an assumed callback result. -/
theorem pending_selected (initial : RegistrationBoundKeySchedule.PublicInitial)
    (material : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed) :
    RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput material seed).1) =
      .ok (.Ok (pending initial material seed)) :=
  (RegistrationBoundKeySchedule.factored_kernel initial material seed).choose_spec.1

/-- The source post-CTX fields can be constructed using a fixed placeholder key before the selected key exists in the client. -/
theorem pending_post (initial : RegistrationBoundKeySchedule.PublicInitial) (key : RootOutput)
    (nonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed) :
    Post.ofPending (pending initial (key, nonce) seed) =
      Post.ofPending (pending initial (RegistrationBoundKeySchedule.zero, nonce) seed) := by
  have same := post_key (RegistrationBoundKeySchedule.restore initial)
    (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero) rfl key RegistrationBoundKeySchedule.zero nonce seed
  change erase (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed).1)) =
    erase (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput (RegistrationBoundKeySchedule.zero, nonce) seed).1)) at same
  rw [pending_selected, pending_selected] at same
  exact core.result.Result.Ok.inj (RustM.ok.inj same)

/-- The executable post-record descriptor uses literal source resumes at a fixed placeholder key, preserving every source refusal/failure branch. -/
def post (initial : RegistrationBoundKeySchedule.PublicInitial) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) : RustM (core.result.Result Post pqxdh.ServerState) :=
  erase (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
    (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
    (RawCtxKdfRequestTable.fullResponse (RawCtxKdfRequestTable.assemble (RegistrationBoundKeySchedule.zero, seed.1, nonce))))

/-- The executable placeholder descriptor is exactly the actual source post-record descriptor for any selected key32. -/
theorem post_joined (initial : RegistrationBoundKeySchedule.PublicInitial) (key : RootOutput)
    (nonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed) :
    erase (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed).1)) = post initial nonce seed :=
  post_key (RegistrationBoundKeySchedule.restore initial)
    (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero) rfl key RegistrationBoundKeySchedule.zero nonce seed

/-- The concrete selected source capability contains precisely the supplied key and nonce, derived from the actual second KDF resume. -/
theorem pending_material (initial : RegistrationBoundKeySchedule.PublicInitial)
    (material : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed) :
    (pending initial material seed).pending.seal.material = RawCtxFreshChainCut.concreteMaterial material := by
  obtain ⟨kernel, next, selected, context, _kernelRun, initialRun, resumed, _sent⟩ :=
    RegistrationSeedKernel.source_send (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ seed.2))
      (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput material seed).1)
  have actual := pending_selected initial material seed
  simp only [RegistrationSeedErasure.selected, initialRun, bind_tc_ok, resumed] at actual
  have selectedEq : selected = pending initial material seed := core.result.Result.Ok.inj (RustM.ok.inj actual)
  rw [← selectedEq]
  simp only [registration.ServerInitialSeal.resume, record_effects.RecordSendKdf.resume,
    RawCtxSourceSend.resumeSend_exact, bind_tc_ok, RustM.ok.injEq, core.result.Result.Ok.injEq] at resumed
  rw [← resumed]
  obtain ⟨step, stepped, fields⟩ := RawCtxSourceSend.resumeSend_fields next.pending.pending
    (RawCtxKdfRequestTable.fullResponse (PqxdhDeploymentHiddenLayout.joinOutput material seed).1)
  have stepEq := RustM.ok.inj (stepped.symm.trans (PqxdhRecordLiftSeed.response_step _))
  rw [stepEq] at fields
  change (RawCtxSourceSend.resumeSend next.pending.pending _).material = _
  rw [fields]
  change RawCtxFreshChainCut.concreteMaterial
    (PqxdhOrderedChainHybrids.material (RawCtxKdfRequestTable.assemble (material.1, seed.1, material.2))) = _
  rw [material_assemble]

/-- The actual source sealing key and nonce are exactly the supplied material coordinates. -/
theorem pending_arguments (initial : RegistrationBoundKeySchedule.PublicInitial)
    (material : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key (pending initial material seed) = material.1 ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce (pending initial material seed) = material.2 := by
  constructor <;> apply Subtype.ext
  all_goals simp [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key,
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce, pending_material,
    RawCtxFreshChainCut.concreteMaterial, absBytes, List.map_map, Function.comp_def]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_arguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_arguments

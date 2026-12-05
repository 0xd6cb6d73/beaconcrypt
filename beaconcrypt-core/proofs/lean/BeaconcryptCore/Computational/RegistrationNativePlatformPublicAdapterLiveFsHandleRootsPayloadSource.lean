-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsBeaconStage
/-! The public first-record template is independent of both supplied KDF replies once its actual opaque kernel and material are installed. Generated source resumes retain the exact public state, context, logical key and sequence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement PqxdhRefinement
open BeaconcryptCore.Refinement.RegistrationRecords
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
open PqxdhFullSecretInputKdf (FullOutput)

private def replacePending (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM KernelH × RatchetMaterial) (left right : RootOutput) (output : FullOutput) :
    RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)) := do
  let result ← RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
    (RawCtxSelectedInitialConstructor.response64 (left ++ right)) (RawCtxKdfRequestTable.fullResponse output)
  match result with
  | .Err control => pure (.Err control)
  | .Ok pending => do
      let kernel ← born.1
      pure (.Ok { RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project
        (fun _ => kernel) pending with material := born.2 })

private theorem replace_independent (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM KernelH × RatchetMaterial) (left₁ right₁ : RootOutput) (output₁ : FullOutput)
    (left₂ right₂ : RootOutput) (output₂ : FullOutput) :
    replacePending initial born left₁ right₁ output₁ = replacePending initial born left₂ right₂ output₂ := by
  obtain ⟨bound, boundRun, _boundBytes⟩ := registration_key_id_binding_abs initial.candidate.key_id
  have contextRun : record_effects.SealFrameContext.registration initial.application
      initial.candidate.key_id initial.candidate.server_identity_key_id initial.binding.associated_data =
      .ok (serverRecordContext (RegistrationBoundKeySchedule.restore initial) bound) := by
    simp [record_effects.SealFrameContext.registration, boundRun,
      pqxdh.RegistrationKeyIdBinding.as_bytes, serverRecordContext, RegistrationBoundKeySchedule.restore]
  have kernelRun (left right : RootOutput) :
      pqxdh.concrete.resume_initial_ratchet_kdf
        (PqxdhInitialRatchetComplementarity.serverPending
          (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero))
        (RawCtxSelectedInitialConstructor.response64 (left ++ right)) =
        ConcreteRatchetKernel.from_counters 0#u64 0#u64
          (RawCtxFreshChainCut.concreteChain left) (RawCtxFreshChainCut.concreteChain right) :=
    RegistrationSeedErasure.initial_kernel (RegistrationBoundKeySchedule.restore initial)
      (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero) rfl left right
  simp only [replacePending, RegistrationSeedErasure.selected, registration.ServerInitialKdf.resume,
    pqxdh.server_abort_candidate,
    kernelRun,
    RegistrationBoundKeySchedule.restore, pqxdh.ServerRegistrationCandidate.impl.key_id,
    pqxdh.ServerRegistrationCandidate.impl.server_identity_key_id,
    session.CompletedRegistrationBinding.impl.associated_data, contextRun, bind_tc_ok]
  obtain ⟨empty, emptyRun⟩ : ∃ result, core.slice.Slice.is_empty initial.application = .ok result := ⟨_, rfl⟩
  simp only [ConcreteRatchetKernel.from_counters, RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty,
    empty_material_slots, bind_tc_ok, record_effects.begin_record_send, serverRecordContext, emptyRun]
  cases empty
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_none,
    core.option.Option.is_some, bind_tc_ok, begin_send, ratchet.control.advance_send]
  all_goals simp only [ite_eq_right (by decide : 0#u64 ≠ core.num.U64.MAX),
    show (0#u64 + 1#u64 : RustM _) = .ok 1#u64 from rfl,
    bind_tc_ok, ratchet.control.SendKey.impl.sequence,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
    beq_self_eq_true, ratchet.control.RatchetState.impl.send_sequence, ite_true,
    RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new,
    registration.ServerInitialSeal.resume, record_effects.RecordSendKdf.resume, SendKdf.resume,
    PqxdhRecordLiftSeed.response_step]
  all_goals simp only [Bool.true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind_tc_ok,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project]


/-- The actual fixed public template agrees with arbitrary original supplied KDF replies after installing the same actual kernel and material. -/
theorem initial_pending_responses (initial : RegistrationBoundKeySchedule.PublicInitial)
    (born : RustM KernelH × RatchetMaterial) (left right : RootOutput) (output : FullOutput) :
    initialPendingH initial born =
      (do
        let result ← RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
          (RawCtxSelectedInitialConstructor.response64 (left ++ right)) (RawCtxKdfRequestTable.fullResponse output)
        match result with
        | .Err control => pure (.Err control)
        | .Ok pending => do
            let kernel ← born.1
            pure (.Ok { RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project
              (fun _ => kernel) pending with material := born.2 })) := by
  change replacePending initial born RegistrationBoundKeySchedule.zero RegistrationBoundKeySchedule.zero
    (List.Vector.replicate 76 0) = replacePending initial born left right output
  exact replace_independent initial born _ _ _ left right output

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.initial_pending_responses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.initial_pending_responses

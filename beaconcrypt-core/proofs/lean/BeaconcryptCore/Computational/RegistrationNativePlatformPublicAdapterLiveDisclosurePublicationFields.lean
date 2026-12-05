-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformServerPublication
/-! The actual stateful source response publication preserves the complete completed binding, including its candidate-derived identifier, together with the owned kernel and successor control. Arbitrary actual hash/sign/writer effects and failures remain in the support statement. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields
open RegistrationNativePlatformServerPublication
open RegistrationWorldServerPublication (Result)
open BeaconcryptCore.Refinement.RegistrationInputs (hashBytes)
variable {S Encoded : Type}

private theorem with_cut {Input : Type} (action : RustM Input)
    (next : Input → StateT S ProbComp (RustM (Result Encoded)))
    (published : registration.PublishedServerResponse Encoded) (before after : S)
    (supported : (.ok (.Ok published), after) ∈ support ((continueWith action next).run before)) :
    ∃ value, action = .ok value ∧ (.ok (.Ok published), after) ∈ support ((next value).run before) := by
  cases action with
  | fail error | div => simp [continueWith, StateT.run_pure] at supported
  | ok value => exact ⟨value, rfl, supported⟩

/-- Every actual effectful writer success publishes the exact pending complete kernel and metadata. -/
theorem ready_retains
    (encode : registration.SignedResponseView → StateT S ProbComp (RustM (core.option.Option Encoded)))
    (pending : registration.ServerResponseReady) (published : registration.PublishedServerResponse Encoded)
    (before after : S)
    (supported : (.ok (.Ok published), after) ∈ support ((ready encode pending).run before)) :
    published.kernel = pending.kernel ∧
      published.binding = BeaconcryptCore.Refinement.RegistrationPublication.completedBinding pending.binding pending.candidate.key_id ∧
      published.control = pending.candidate.next_state := by
  obtain ⟨view, _message, called⟩ := with_cut pending.message _ published before after supported
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at called
  obtain ⟨encoded, _encoded, returned⟩ := called
  have finished : (do let value ← encoded.1; pending.publish value) = .ok (.Ok published) :=
    (congrArg Prod.fst returned).symm
  cases response : encoded.1 with
  | fail error | div => simp [response] at finished
  | ok value =>
    rw [response, bind_tc_ok] at finished
    rw [BeaconcryptCore.Refinement.RegistrationPublication.server_publication_refines] at finished
    cases value with
    | none => cases finished
    | some output =>
      cases finished
      exact ⟨rfl, rfl, rfl⟩

/-- Actual optional signing and the subsequent stateful writer retain the exact sequence-one kernel and populated binding on success. -/
theorem signing_retains (impl : QueryImpl RegistrationSigningShared.Spec (StateT S ProbComp))
    (encode : registration.SignedResponseView → StateT S ProbComp (RustM (core.option.Option Encoded)))
    (payload : MldsaTranscriptAuth.Payload) (digest : CtxRomAuth.CtxDigest)
    (pending : registration.ServerResponseSigning) (published : registration.PublishedServerResponse Encoded)
    (before after : S)
    (supported : (.ok (.Ok published), after) ∈ support ((signing impl encode payload digest pending).run before)) :
    published.kernel = pending.kernel ∧
      published.binding = BeaconcryptCore.Refinement.RegistrationPublication.completedBinding pending.binding pending.candidate.key_id ∧
      published.control = pending.candidate.next_state := by
  obtain ⟨request, _request, called⟩ := with_cut pending.request _ published before after supported
  simp only [StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨signature, middle⟩, _signed, tail⟩ := called
  cases signature with
  | none =>
    simp [registration.ServerResponseSigning.resume, pqxdh.server_abort_candidate, continueResult, StateT.run_pure] at tail
  | some signature =>
    obtain ⟨result, resumed, fields⟩ :=
      BeaconcryptCore.Refinement.RegistrationPublication.server_signature_admission_refines pending signature
    rw [resumed] at tail
    cases result with
    | Err previous => simp [continueResult, StateT.run_pure] at tail
    | Ok completed =>
      obtain ⟨candidateEq, bindingEq, kernelEq, _⟩ := fields
      obtain ⟨kernel, binding, control⟩ := ready_retains encode completed published middle after tail
      exact ⟨kernel.trans kernelEq, by simpa only [bindingEq, candidateEq] using binding,
        control.trans (congrArg pqxdh.ServerRegistrationCandidate.next_state candidateEq)⟩

/-- Complete actual hash/sign/publication retains the already consumed source first-record kernel with every stateful writer and primitive effect. -/
theorem program_retains (impl : QueryImpl RegistrationSigningShared.Spec (StateT S ProbComp))
    (encode : registration.SignedResponseView → StateT S ProbComp (RustM (core.option.Option Encoded)))
    (pending : registration.ServerResponseHash) (published : registration.PublishedServerResponse Encoded)
    (before after : S)
    (supported : (.ok (.Ok published), after) ∈ support ((program impl encode pending).run before)) :
    published.kernel = pending.kernel ∧
      published.binding = BeaconcryptCore.Refinement.RegistrationPublication.completedBinding pending.binding pending.candidate.key_id ∧
      published.control = pending.candidate.next_state := by
  obtain ⟨request, _request, called⟩ := with_cut pending.request _ published before after supported
  simp only [StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨digest, middle⟩, _hashed, tail⟩ := called
  obtain ⟨next, resumed, candidateEq, bindingEq, kernelEq, _⟩ :=
    BeaconcryptCore.Refinement.RegistrationPublication.server_response_hash_refines pending
      (RegistrationAuthenticationShared.digestArray digest)
  rw [resumed] at tail
  obtain ⟨kernel, binding, control⟩ := signing_retains impl encode ⟨.server, hashBytes request⟩ digest next published middle after tail
  exact ⟨kernel.trans kernelEq, by simpa only [bindingEq, candidateEq] using binding,
    control.trans (congrArg pqxdh.ServerRegistrationCandidate.next_state candidateEq)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.ready_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.ready_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.signing_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.signing_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains

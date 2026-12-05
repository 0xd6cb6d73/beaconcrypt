-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual symbolic Server root callback's reply is the completed agreement root, for any root service. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation)
variable {n : Nat} {KemSK E S : Type} {source : RegistrationNativeMldsa.Source}

/-- A supported root step that completes the Server agreement used that literal callback reply; the service may be real or hybrid. -/
theorem root_step (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (pending : agreement.RootKdfPending)
    (word : RegistrationNativeSecretWord.Word) (final : Frame) (completed : agreement.ServerAgreement) (before after : S × State)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks service)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.RootKdf pending, word⟩)).run before))
    (finished : final.skeleton = .ServerComplete completed) :
    ∃ request, ∃ reply, ∃ middle,
      (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).request = .ok request ∧
      (reply, middle) ∈ support ((interpretation checks service (.root request, word)).run before) ∧
      after = middle ∧ reply = .Some completed.root.bytes := by
  let actual := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  obtain ⟨request, requested, _input, _info⟩ := BeaconcryptCore.Refinement.KeyAgreement.root_request_refines actual
  change actual.request = .ok request at requested
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, actual, requested,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, same⟩ := supported
  have stateEq : after = middle := congrArg Prod.snd same
  have advanceEq := (congrArg Prod.fst same).symm
  change (fun skeleton => (⟨skeleton, word⟩ : Frame)) <$> actual.resume reply = .ok final at advanceEq
  have resumed : actual.resume reply = .ok (.ServerComplete completed) := by
    cases result : actual.resume reply with
    | fail error => rw [result] at advanceEq; cases advanceEq
    | div => rw [result] at advanceEq; cases advanceEq
    | ok effect =>
      rw [result] at advanceEq
      change RustM.ok (⟨effect, word⟩ : Frame) = RustM.ok final at advanceEq
      have phase := congrArg Frame.skeleton (RustM.ok.inj advanceEq)
      exact congrArg RustM.ok (phase.trans finished)
  have replyEq := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.resume_root actual reply completed resumed).1
  exact ⟨request, reply, middle, requested, called, stateEq, replyEq⟩

#guard_full_output_values root_step includes [RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.resume_root]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step

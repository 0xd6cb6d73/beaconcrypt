-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion
/-! The actual Beacon root continuation identifies the literal returned root value under arbitrary root services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)

theorem resume_beacon_root (pending : agreement.RootKdfPending)
    (reply : core.option.Option (Array Std.U8 32#usize)) (completed : agreement.BeaconAgreement)
    (resumed : pending.resume reply = .ok (.BeaconComplete completed)) : reply = .Some completed.root.bytes := by
  cases reply with
  | none =>
    rw [KeyAgreement.root_failure_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed <;> cases resumed
  | some value =>
    rw [KeyAgreement.root_success_refines] at resumed
    cases candidate : pending.candidate <;> simp only [candidate] at resumed
    · cases resumed
    · cases RustM.ok.inj resumed
      rfl

theorem beacon_root_step {S : Type}
    (service : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT S ProbComp))
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word) (final : Frame)
    (completed : agreement.BeaconAgreement) (before after : S)
    (supported : (.ok final, after) ∈ support ((simulateQ service
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.RootKdf pending, word⟩)).run before))
    (finished : final.skeleton = .BeaconComplete completed) :
    ∃ request reply middle,
      (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).request = .ok request ∧
      (reply, middle) ∈ support ((service (.root request, word)).run before) ∧
      after = middle ∧ reply = .Some completed.root.bytes ∧ final.word = word := by
  let actual := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  obtain ⟨request, requested, _input, _info⟩ := KeyAgreement.root_request_refines actual
  change actual.request = .ok request at requested
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, actual, requested,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, same⟩ := supported
  have stateEq : after = middle := congrArg Prod.snd same
  have advanceEq := (congrArg Prod.fst same).symm
  change (fun skeleton => (⟨skeleton, word⟩ : Frame)) <$> actual.resume reply = .ok final at advanceEq
  have resumed : actual.resume reply = .ok (.BeaconComplete completed) ∧ final.word = word := by
    cases result : actual.resume reply with
    | fail error => rw [result] at advanceEq; cases advanceEq
    | div => rw [result] at advanceEq; cases advanceEq
    | ok effect =>
      rw [result] at advanceEq
      change RustM.ok (⟨effect, word⟩ : Frame) = RustM.ok final at advanceEq
      have phase := congrArg Frame.skeleton (RustM.ok.inj advanceEq)
      exact ⟨congrArg RustM.ok (phase.trans finished), (congrArg Frame.word (RustM.ok.inj advanceEq)).symm⟩
  exact ⟨request, reply, middle, requested, called, stateEq, resume_beacon_root actual reply completed resumed.1, resumed.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.resume_beacon_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.resume_beacon_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.beacon_root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.beacon_root_step

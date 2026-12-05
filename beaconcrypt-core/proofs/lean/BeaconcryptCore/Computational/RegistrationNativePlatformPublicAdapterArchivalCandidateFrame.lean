-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService
/-! Local actual-controller facts for the selected KEM-word frame. Changing only the retained KEM word leaves every DH getter operand unchanged; a completed root callback erases the retained preimage before producing the same root-bound public registration. These local facts do not themselves establish independence of the whole adaptive archival continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame
private theorem map_ok {A B : Type} (function : A → B) (value : A) :
    function <$> RustM.ok value = RustM.ok (function value) := rfl

def clearCandidate : agreement.AgreementCandidate → agreement.AgreementCandidate
  | .Server pending binding => .Server {pending with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} binding
  | .Beacon pending binding ciphertext => .Beacon {pending with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} binding ciphertext

def clearPending (pending : agreement.RootKdfPending) : agreement.RootKdfPending := ⟨clearCandidate pending.candidate⟩

/-- Root resumption reads no retained preimage in either the successful or aborted actual source branch. -/
theorem root_resume_clear (pending : agreement.RootKdfPending) (reply : core.option.Option (Array Std.U8 32#usize)) :
    pending.resume reply = (clearPending pending).resume reply := by
  cases reply with
  | none =>
    rw [BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines, BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines]
    cases pending with
    | mk candidate => cases candidate <;> rfl
  | some root =>
    rw [BeaconcryptCore.Refinement.KeyAgreement.root_success_refines, BeaconcryptCore.Refinement.KeyAgreement.root_success_refines]
    cases pending with
    | mk candidate => cases candidate <;> rfl

/-- Equal actual registration metadata after preimage erasure gives the exact same root callback continuation for every reply. -/
theorem root_resume_frame (left right : agreement.RootKdfPending)
    (same : clearPending left = clearPending right) (reply : core.option.Option (Array Std.U8 32#usize)) :
    left.resume reply = right.resume reply := by
  rw [root_resume_clear left, root_resume_clear right, same]

def setKem (state : agreement.AgreementState) (word : Array Std.U8 32#usize) : agreement.AgreementState :=
  {state with kem := ⟨word⟩}

/-- The actual next DH role and public operand are independent of the retained KEM word at every one of the four source positions. -/
theorem dh_request_frame (state : agreement.AgreementState) (word : Array Std.U8 32#usize) (position : agreement.DhPosition) :
    (⟨setKem state word, position⟩ : agreement.DhPending).request = (⟨state, position⟩ : agreement.DhPending).request := by
  cases position <;> cases state.input <;> rfl

def clearEffect : agreement.AgreementEffect → agreement.AgreementEffect
  | .RootKdf pending => .RootKdf (clearPending pending)
  | other => other

/-- Actual DH admission and all retained registration metadata depend on the four DH replies and public state, while only the erased root preimage changes with the KEM word. -/
theorem finish_dh_frame (state : agreement.AgreementState) (left right : Array Std.U8 32#usize) :
    clearEffect <$> agreement.finish_dh (setKem state left) = clearEffect <$> agreement.finish_dh (setKem state right) := by
  by_cases valid : Pqxdh.dhNonZero (absDHs (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets state))
  · obtain ⟨rootLeft, builtLeft, _bytesLeft⟩ := (build_root_key_input_abs
      (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets (setKem state left))).1
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    obtain ⟨rootRight, builtRight, _bytesRight⟩ := (build_root_key_input_abs
      (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets (setKem state right))).1
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    simp only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem] at builtLeft builtRight
    cases input : state.input with
    | Server control status registration binding =>
      obtain ⟨identifier, identifierRun⟩ := BeaconcryptCore.PanicFreedom.registration_id_ok registration
      cases status <;> simp [setKem, agreement.finish_dh, ratchet.RatchetChain.as_bytes, input,
        session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
        pqxdh.server_accept, pqxdh.validate_registration_status, builtLeft, builtRight, identifierRun,
        map_ok, clearEffect, clearPending, clearCandidate]
    | Beacon control binding response ciphertext =>
      by_cases identity : absBytes control.expected_server_binding.identity_public_key = absBytes response.identity_key
      all_goals simp [setKem, agreement.finish_dh, ratchet.RatchetChain.as_bytes, input, pqxdh.beacon_prepare_finish,
        array_eq_abs, identity, builtLeft, builtRight, map_ok, clearEffect, clearPending, clearCandidate, pqxdh.beacon_abort_init]
  · have leftBad := BeaconcryptCore.Refinement.KeyAgreement.zero_dh_rejects (setKem state left)
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    have rightBad := BeaconcryptCore.Refinement.KeyAgreement.zero_dh_rejects (setKem state right)
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    rw [leftBad, rightBad]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.root_resume_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.root_resume_clear

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.root_resume_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.root_resume_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.dh_request_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.dh_request_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.finish_dh_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.finish_dh_frame

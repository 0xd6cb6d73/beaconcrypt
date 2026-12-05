-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateFrame
/-! Exact final32-byte KEM substitution in actual source root requests. The public/DH160-byte prefix and all root-bound registration metadata are retained; source root resumption discards that input after its callback. This local representation is not a whole-execution independence premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix
private theorem map_ok {A B : Type} (function : A → B) (value : A) :
    function <$> RustM.ok value = RustM.ok (function value) := rfl
open RegistrationNativePlatformPublicAdapterArchivalCandidateFrame (setKem clearPending)

def replace (input : Array Std.U8 192#usize) (word : Array Std.U8 32#usize) : Array Std.U8 192#usize :=
  ⟨input.val.take 160 ++ word.val, by have first := input.property; have second := word.property; simp_all⟩

/-- Replacing the KEM word retains every earlier actual input byte and changes exactly the final32-byte field. -/
theorem replace_bytes (input : Array Std.U8 192#usize) (word : Array Std.U8 32#usize) :
    absBytes (replace input word) = (absBytes input).take 160 ++ absBytes word := by
  simp [replace, absBytes, List.map_take]

def headBytes (state : agreement.AgreementState) : Pqxdh.Bytes :=
  Pqxdh.padFF32 ++ absBytes state.dh1.bytes ++ absBytes state.dh2.bytes ++ absBytes state.dh3.bytes ++ absBytes state.dh4.bytes

/-- The typed four-DH/FF headBytes is the actual fixed160-byte address of the correlated-root family. -/
theorem prefix_length (state : agreement.AgreementState) : (headBytes state).length = 160 := by
  simp [headBytes, Pqxdh.padFF32]

/-- Exact source input assembly validates suffix replacement without a hash collision or metadata injectivity assumption. -/
theorem replace_input (state : agreement.AgreementState) (left right : Array Std.U8 32#usize)
    (leftInput rightInput : Array Std.U8 192#usize)
    (leftBytes : absBytes leftInput = headBytes state ++ absBytes left)
    (rightBytes : absBytes rightInput = headBytes state ++ absBytes right) :
    replace rightInput left = leftInput := by
  apply Subtype.ext
  apply (absBytes_inj_iff _ _).mp
  rw [replace_bytes, leftBytes, rightBytes]
  simp [prefix_length]

/-- Re-evaluating the same opaque KEM word overwrites only the suffix and retains the exact original160-byte address. -/
theorem replace_replace (input : Array Std.U8 192#usize) (left right : Array Std.U8 32#usize) :
    replace (replace input right) left = replace input left := by
  apply Subtype.ext
  have length := input.property
  simp [replace, length]

def candidate (original : agreement.AgreementCandidate) (word : Array Std.U8 32#usize) : agreement.AgreementCandidate :=
  match original with
  | .Server pending binding => .Server {pending with root_key_input := ⟨replace pending.root_key_input.bytes word⟩} binding
  | .Beacon pending binding ciphertext => .Beacon {pending with root_key_input := ⟨replace pending.root_key_input.bytes word⟩} binding ciphertext

def pending (original : agreement.RootKdfPending) (word : Array Std.U8 32#usize) : agreement.RootKdfPending :=
  ⟨candidate original.candidate word⟩

/-- The retained original source root metadata is unchanged by the exact KEM suffix replacement. -/
theorem clear_pending (original : agreement.RootKdfPending) (word : Array Std.U8 32#usize) :
    clearPending (pending original word) = clearPending original := by
  cases original with
  | mk original => cases original <;> rfl

/-- The actual root callback continuation has no KEM-word dependence after the root reply in any branch. -/
theorem resume_pending (original : agreement.RootKdfPending) (word : Array Std.U8 32#usize)
    (reply : core.option.Option (Array Std.U8 32#usize)) :
    (pending original word).resume reply = original.resume reply :=
  RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.root_resume_frame _ _ (clear_pending original word) reply

def effect (word : Array Std.U8 32#usize) : agreement.AgreementEffect → agreement.AgreementEffect
  | .RootKdf original => .RootKdf (pending original word)
  | other => other

/-- Exact actual source root admission differs only in its final32-byte KEM suffix; all rejected, consumed and identity-mismatch continuations remain literal. -/
theorem finish_dh_replace (state : agreement.AgreementState) (left right : Array Std.U8 32#usize) :
    effect left <$> agreement.finish_dh (setKem state right) = agreement.finish_dh (setKem state left) := by
  by_cases valid : Pqxdh.dhNonZero (absDHs (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets state))
  · obtain ⟨rootLeft, builtLeft, bytesLeft⟩ := (build_root_key_input_abs
      (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets (setKem state left))).1
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    obtain ⟨rootRight, builtRight, bytesRight⟩ := (build_root_key_input_abs
      (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets (setKem state right))).1
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    have replaced : replace rootRight.bytes left = rootLeft.bytes := replace_input state left right _ _
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, Pqxdh.pqxdhIKM, headBytes] using bytesLeft)
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, Pqxdh.pqxdhIKM, headBytes] using bytesRight)
    simp only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem] at builtLeft builtRight
    cases input : state.input with
    | Server control status registration binding =>
      obtain ⟨identifier, identifierRun⟩ := BeaconcryptCore.PanicFreedom.registration_id_ok registration
      cases status <;> simp [setKem, agreement.finish_dh, ratchet.RatchetChain.as_bytes, input,
        session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
        pqxdh.server_accept, pqxdh.validate_registration_status, builtLeft, builtRight, identifierRun,
        map_ok, effect, pending, candidate, replaced]
    | Beacon control binding response ciphertext =>
      by_cases identity : absBytes control.expected_server_binding.identity_public_key = absBytes response.identity_key
      all_goals simp [setKem, agreement.finish_dh, ratchet.RatchetChain.as_bytes, input, pqxdh.beacon_prepare_finish,
        array_eq_abs, identity, builtLeft, builtRight, map_ok, effect, pending, candidate, replaced, pqxdh.beacon_abort_init]
  · have leftBad := BeaconcryptCore.Refinement.KeyAgreement.zero_dh_rejects (setKem state left)
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    have rightBad := BeaconcryptCore.Refinement.KeyAgreement.zero_dh_rejects (setKem state right)
      (by simpa only [BeaconcryptCore.Refinement.KeyAgreement.stateSecrets, setKem, absDHs] using valid)
    rw [leftBad, rightBad]
    rfl

/-- The actual getter submits the same fixed label and original first160 bytes, with only its final KEM word replaced. -/
theorem request_pending (original : agreement.RootKdfPending) (word : Array Std.U8 32#usize) :
    (pending original word).request = (fun request => {request with input := replace request.input word}) <$> original.request := by
  cases original with
  | mk original => cases original <;>
      simp [pending, candidate, agreement.RootKdfPending.request,
        pqxdh.PendingServerRegistration.impl.root_key_input, pqxdh.BeaconRegistrationCandidate.impl.root_key_input,
        pqxdh.RootKeyInput.as_bytes, map_ok]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.prefix_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.prefix_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.clear_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.clear_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.resume_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.resume_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.finish_dh_replace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.finish_dh_replace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.request_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.request_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_replace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_replace

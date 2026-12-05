-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationAgreementRootBounds
/-! Actual source agreement reaches honest roots only through its FF32/four-DH/KEM input constructor. The invariant is derived from the literal controller, including all rejected replies and fuel boundaries; arbitrary caller-created RootKdfPending values are not assumed to have this shape. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootShape
open BeaconcryptCore.Refinement

def input (pending : agreement.RootKdfPending) : Array Std.U8 192#usize := match pending.candidate with
  | .Server registration _ => registration.root_key_input.bytes
  | .Beacon registration _ _ => registration.root_key_input.bytes

def Valid : agreement.AgreementEffect → Prop
  | .RootKdf pending => (absBytes (input pending)).take 32 = Pqxdh.padFF32
  | _ => True

/-- Every actual successful DH admission builds the literal FF32 prefix before any root request can occur. -/
theorem finish_valid (state : agreement.AgreementState) (final : agreement.AgreementEffect)
    (resumed : agreement.finish_dh state = .ok final) : Valid final := by
  by_cases nonzero : Pqxdh.dhNonZero (absDHs (KeyAgreement.stateSecrets state))
  · obtain ⟨root, built, bytes⟩ := (build_root_key_input_abs (KeyAgreement.stateSecrets state)).1 nonzero
    have first : (absBytes root.bytes).take 32 = Pqxdh.padFF32 := by simp [bytes, Pqxdh.pqxdhIKM, Pqxdh.padFF32]
    simp only [KeyAgreement.stateSecrets] at built
    cases sourceInput : state.input with
    | Server control status registration binding =>
      obtain ⟨identifier, identifierRun⟩ := BeaconcryptCore.PanicFreedom.registration_id_ok registration
      cases status <;> simp_all [agreement.finish_dh, ratchet.RatchetChain.as_bytes,
        session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
        pqxdh.server_accept, pqxdh.validate_registration_status, Valid, input]
      all_goals subst final
      all_goals simp_all
    | Beacon control binding response ciphertext =>
      by_cases identity : absBytes control.expected_server_binding.identity_public_key = absBytes response.identity_key
      all_goals simp_all [agreement.finish_dh, ratchet.RatchetChain.as_bytes, pqxdh.beacon_prepare_finish,
        array_eq_abs, pqxdh.beacon_abort_init]
      all_goals subst final
      all_goals simp_all [Valid, input]
  · rw [KeyAgreement.zero_dh_rejects state nonzero] at resumed
    simp only [← RustM.ok.inj resumed, Valid]

attribute [local irreducible] agreement.finish_dh

/-- Every literal source edge preserves the admitted root-input shape; the fourth DH edge is the sole constructor of a new root request. -/
theorem step_valid {initial final : agreement.AgreementEffect}
    (edge : RegistrationAgreementExecutor.Step initial final) : Valid final := by
  cases edge with
  | dh pending request reply next requested resumed =>
    cases reply with
    | none => simp only [← RustM.ok.inj ((KeyAgreement.rejection_refines pending.state).symm.trans resumed), Valid]
    | some shared =>
      rcases pending with ⟨state, position⟩
      cases position with
      | First | Second | Third => simp only [← RustM.ok.inj resumed, Valid]
      | Fourth =>
        apply finish_valid {state with dh4 := ⟨shared⟩} final
        simpa only [agreement.DhPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok] using resumed
  | convertPublic pending request reply next requested resumed
  | generate pending request reply next requested resumed
  | decapsulate pending request reply next requested resumed =>
    cases reply with
    | none => simp only [← RustM.ok.inj ((KeyAgreement.rejection_refines pending.state).symm.trans resumed), Valid]
    | some value => simp only [← RustM.ok.inj resumed, Valid]
  | convertSecret pending request reply next requested resumed =>
    cases reply with
    | false => simp only [← RustM.ok.inj ((KeyAgreement.rejection_refines pending.state).symm.trans resumed), Valid]
    | true =>
      cases sourceInput : pending.state.input <;>
        simp only [agreement.SecretConversionPending.resume, sourceInput, ite_true] at resumed
      all_goals simp only [← RustM.ok.inj resumed, Valid]
  | encapsulate pending request reply next requested resumed =>
    cases reply with
    | none => simp only [← RustM.ok.inj ((KeyAgreement.rejection_refines pending.state).symm.trans resumed), Valid]
    | some pair =>
      rcases pair with ⟨ciphertext, shared⟩
      simp only [← RustM.ok.inj resumed, Valid]
  | root pending request reply next requested resumed =>
    cases reply <;> simp only [KeyAgreement.root_failure_refines, KeyAgreement.root_success_refines] at resumed
    all_goals cases sourceCandidate : pending.candidate
    all_goals simp only [sourceCandidate] at resumed
    all_goals simp only [← RustM.ok.inj resumed, Valid]
  | rejected aborted | server completed | beacon completed => trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootShape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootShape.finish_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootShape.finish_valid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootShape.step_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootShape.step_valid

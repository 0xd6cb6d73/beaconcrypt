-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationAgreementMetadata
/-! The exact source agreement driver retains the authenticated Beacon identity through every Server getter, DH continuation, root admission and input clearing. These functional field laws impose no key-distribution or success premise beyond the reached source completion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationAgreementIdentityFields
open BeaconcryptCore.Refinement
open RegistrationAgreementExecutor

def InputIdentity (key : Array U8 32#usize) : agreement.AgreementInput → Prop
  | .Server _ _ registration _ => registration.beacon_identity_public_key = key
  | .Beacon _ _ _ _ => True

def CandidateIdentity (key : Array U8 32#usize) : agreement.AgreementCandidate → Prop
  | .Server candidate _ => candidate.beacon_identity_public_key = key
  | .Beacon _ _ _ => True

def Retains (key : Array U8 32#usize) : agreement.AgreementEffect → Prop
  | .Rejected _ => True
  | .ConvertPublic pending => InputIdentity key pending.state.input
  | .ConvertSecret pending => InputIdentity key pending.state.input
  | .GenerateEphemeral pending => InputIdentity key pending.state.input
  | .Encapsulate pending => InputIdentity key pending.state.input
  | .Decapsulate pending => InputIdentity key pending.state.input
  | .Dh pending => InputIdentity key pending.state.input
  | .RootKdf pending => CandidateIdentity key pending.candidate
  | .ServerComplete completed => completed.pending.beacon_identity_public_key = key
  | .BeaconComplete _ => True

private theorem reject_retains (state : agreement.AgreementState) (key : Array U8 32#usize)
    (final : agreement.AgreementEffect) (actual : state.reject = .ok final) : Retains key final := by
  rw [KeyAgreement.rejection_refines] at actual
  cases RustM.ok.inj actual
  trivial

/-- Actual fourth-DH admission copies the original verified Beacon identity into its pending root candidate. -/
theorem finish_dh_retains (key : Array U8 32#usize) (state : agreement.AgreementState)
    (final : agreement.AgreementEffect) (prior : InputIdentity key state.input)
    (actual : agreement.finish_dh state = .ok final) : Retains key final := by
  cases inputEq : state.input with
  | Server control status registration binding =>
    obtain ⟨root, rootRun⟩ := BeaconcryptCore.PanicFreedom.build_root_key_input_ok (KeyAgreement.stateSecrets state)
    obtain ⟨rid, ridRun⟩ := BeaconcryptCore.PanicFreedom.registration_id_ok registration
    simp only [KeyAgreement.stateSecrets] at rootRun
    simp only [InputIdentity, inputEq] at prior
    cases status <;> cases root <;>
      simp only [agreement.finish_dh, inputEq, ratchet.RatchetChain.as_bytes, bind_tc_ok,
        session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding,
        pqxdh.server_accept, pqxdh.validate_registration_status, rootRun, ridRun] at actual <;>
      cases RustM.ok.inj actual <;> first | exact prior | trivial
  | Beacon control binding response application =>
    obtain ⟨prepared, preparedRun⟩ := BeaconcryptCore.PanicFreedom.beacon_prepare_finish_ok control
      { response_server_identity := response.identity_key, assigned_key_id := response.key_id,
        shared_secrets := { dh1 := state.dh1.bytes, dh2 := state.dh2.bytes, dh3 := state.dh3.bytes, dh4 := state.dh4.bytes, kem_shared_secret := state.kem.bytes } }
    simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok, inputEq, preparedRun] at actual
    cases prepared with
    | Ok candidate => cases RustM.ok.inj actual; trivial
    | Err error =>
      simp only [bind_tc_ok, pqxdh.beacon_abort_init] at actual
      cases RustM.ok.inj actual
      trivial

theorem step_retains (key : Array U8 32#usize) {initial final : agreement.AgreementEffect}
    (edge : Step initial final) (prior : Retains key initial) : Retains key final := by
  cases edge with
  | convertPublic pending request reply final requested resumed =>
      cases reply with
      | none => exact reject_retains pending.state key final resumed
      | some key =>
          simp only [agreement.PublicConversionPending.resume] at resumed
          cases RustM.ok.inj resumed
          exact prior
  | convertSecret pending request reply final requested resumed =>
      cases reply with
      | false => exact reject_retains pending.state key final resumed
      | true =>
          cases inputEq : pending.state.input <;>
            simp only [agreement.SecretConversionPending.resume, inputEq,
              ↓reduceIte] at resumed <;>
            cases RustM.ok.inj resumed <;> exact prior
  | generate pending request reply final requested resumed =>
      cases reply with
      | none => exact reject_retains pending.state key final resumed
      | some key =>
          simp only [agreement.EphemeralPending.resume] at resumed
          cases RustM.ok.inj resumed
          exact prior
  | encapsulate pending request reply final requested resumed =>
      cases reply with
      | none => exact reject_retains pending.state key final resumed
      | some pair =>
          obtain ⟨ciphertext, shared⟩ := pair
          simp only [agreement.EncapsulationPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
          cases RustM.ok.inj resumed
          exact prior
  | decapsulate pending request reply final requested resumed =>
      cases reply with
      | none => exact reject_retains pending.state key final resumed
      | some shared =>
          simp only [agreement.DecapsulationPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
          cases RustM.ok.inj resumed
          exact prior
  | dh pending request reply final requested resumed =>
      cases reply with
      | none => exact reject_retains pending.state key final resumed
      | some shared =>
          cases positionEq : pending.position with
          | First =>
              simp only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
              cases RustM.ok.inj resumed
              exact prior
          | Second =>
              simp only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
              cases RustM.ok.inj resumed
              exact prior
          | Third =>
              simp only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
              cases RustM.ok.inj resumed
              exact prior
          | Fourth =>
              apply finish_dh_retains key { pending.state with dh4 := ⟨shared⟩ } final prior
              simpa only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes,
                bind_tc_ok] using resumed
  | root pending request reply final requested resumed =>
      cases reply with
      | none =>
          rw [BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines] at resumed
          cases candidateEq : pending.candidate <;> simp only [candidateEq] at resumed <;>
            cases RustM.ok.inj resumed <;> trivial
      | some root =>
          rw [BeaconcryptCore.Refinement.KeyAgreement.root_success_refines] at resumed
          cases candidateEq : pending.candidate <;> simp only [candidateEq] at resumed <;>
            cases RustM.ok.inj resumed <;> first
            | trivial
            | simpa only [Retains, CandidateIdentity, candidateEq] using prior
  | rejected => exact prior
  | server => exact prior
  | beacon => exact prior

theorem run_retains (key : Array U8 32#usize) {initial final : agreement.AgreementEffect}
    (run : Run initial final) (prior : Retains key initial) : Retains key final := by
  induction run with
  | refl => exact prior
  | cons first rest ih => exact ih (step_retains key first prior)

theorem server_entry_retains (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (initial : agreement.AgreementEffect)
    (actual : agreement.begin_server_agreement control status authenticated = .ok initial) :
    Retains authenticated.registration.beacon_identity_public_key initial := by
  cases status with
  | Consumed =>
      rw [(BeaconcryptCore.Refinement.KeyAgreement.server_entry_refines control authenticated).1] at actual
      cases RustM.ok.inj actual
      trivial
  | Fresh =>
      rw [(BeaconcryptCore.Refinement.KeyAgreement.server_entry_refines control authenticated).2] at actual
      simp only [agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, bind_tc_ok] at actual
      cases RustM.ok.inj actual
      rfl

/-- Every actual successful Server agreement retains its exact authenticated Beacon identity. -/
theorem server_identity (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (completed : agreement.ServerAgreement)
    (supported : .ok (.ServerComplete completed) ∈ support (server control status authenticated)) :
    completed.pending.beacon_identity_public_key = authenticated.registration.beacon_identity_public_key := by
  obtain ⟨initial, started, ran⟩ := server_sound control status authenticated _ supported
  exact run_retains authenticated.registration.beacon_identity_public_key ran
    (server_entry_retains control status authenticated initial started)

/-- The complete interpreted source Server agreement derives the same identity field internally while retaining every original backend poststate. -/
theorem interpreted_server_identity {S : Type}
    (implementation : QueryImpl Spec (StateT S ProbComp)) (before after : S)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (completed : agreement.ServerAgreement)
    (supported : (.ok (.ServerComplete completed), after) ∈ support
      ((simulateQ implementation (server control status authenticated)).run before)) :
    completed.pending.beacon_identity_public_key = authenticated.registration.beacon_identity_public_key := by
  apply server_identity control status authenticated completed
  apply OracleComp.support_simulateQ_run'_subset implementation _ before
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst supported

end BeaconcryptCore.Computational.RegistrationAgreementIdentityFields

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.finish_dh_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.finish_dh_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.step_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.step_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.run_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.run_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.server_entry_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.server_entry_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.server_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.server_identity

/-- info: 'BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.interpreted_server_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationAgreementIdentityFields.interpreted_server_identity

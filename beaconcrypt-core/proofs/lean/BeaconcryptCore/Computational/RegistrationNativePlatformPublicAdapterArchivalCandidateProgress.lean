-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix
/-! Actual agreement phase evaluation for an opaque KEM word. Public conversion, DH operands, metadata, failures and completed root replies are retained; only transient KEM storage and the final root-input suffix are evaluated. These source equations are local ingredients for the complete candidate-free client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress
open RegistrationNativePlatformPublicAdapterArchivalCandidateFrame (setKem)
private theorem map_ok {A B : Type} (function : A → B) (value : A) :
    function <$> RustM.ok value = RustM.ok (function value) := rfl

def phase (word : Array Std.U8 32#usize) : agreement.AgreementEffect → agreement.AgreementEffect
  | .ConvertPublic original => .ConvertPublic {original with state := setKem original.state word}
  | .ConvertSecret original => .ConvertSecret {original with state := setKem original.state word}
  | .GenerateEphemeral original => .GenerateEphemeral {original with state := setKem original.state word}
  | .Encapsulate original => .Encapsulate {original with state := setKem original.state word}
  | .Decapsulate original => .Decapsulate {original with state := setKem original.state word}
  | .Dh original => .Dh {original with state := setKem original.state word}
  | .RootKdf original => .RootKdf (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original word)
  | other => other

/-- Root admission has no remaining transient KEM state outside its exact root-input suffix. -/
theorem finish_shape (state : agreement.AgreementState) (word : Array Std.U8 32#usize) :
    phase word <$> agreement.finish_dh state =
      RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.effect word <$> agreement.finish_dh state := by
  cases input : state.input with
  | Server control status verified binding =>
    obtain ⟨accepted, acceptedRun⟩ := BeaconcryptCore.PanicFreedom.server_accept_ok control verified status binding.server_pin.binding
      {ephemeral_public_key := state.ephemeral_public_key, kem_ciphertext := state.kem_ciphertext}
      {dh1 := state.dh1.bytes, dh2 := state.dh2.bytes, dh3 := state.dh3.bytes, dh4 := state.dh4.bytes, kem_shared_secret := state.kem.bytes}
    simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok, input,
      session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding, acceptedRun]
    cases accepted with
    | Ok result => cases result; rfl
    | Err error => rfl
  | Beacon control binding response application =>
    obtain ⟨prepared, preparedRun⟩ := BeaconcryptCore.PanicFreedom.beacon_prepare_finish_ok control
      {response_server_identity := response.identity_key, assigned_key_id := response.key_id,
        shared_secrets := {dh1 := state.dh1.bytes, dh2 := state.dh2.bytes, dh3 := state.dh3.bytes, dh4 := state.dh4.bytes, kem_shared_secret := state.kem.bytes}}
    simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok, input, preparedRun]
    cases prepared <;> rfl

/-- Every actual DH resumption commutes with KEM-word evaluation, including rejected DH replies and final source root admission. -/
theorem dh_resume (state : agreement.AgreementState) (left right : Array Std.U8 32#usize)
    (position : agreement.DhPosition) (reply : core.option.Option (Array Std.U8 32#usize)) :
    phase left <$> (⟨setKem state right, position⟩ : agreement.DhPending).resume reply =
      (⟨setKem state left, position⟩ : agreement.DhPending).resume reply := by
  cases reply with
  | none =>
    simp only [agreement.DhPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
    cases state.input <;> rfl
  | some shared =>
    cases position with
    | First | Second | Third => rfl
    | Fourth =>
      simp only [agreement.DhPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok]
      rw [finish_shape]
      exact RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.finish_dh_replace {state with dh4 := ⟨shared⟩} left right

/-- All pre-root public/conversion/KEM getter operands retain the same source role and public value when only the transient KEM word changes. -/
theorem getter_frames (state : agreement.AgreementState) (word : Array Std.U8 32#usize) :
    (⟨setKem state word⟩ : agreement.PublicConversionPending).public_key = (⟨state⟩ : agreement.PublicConversionPending).public_key ∧
    (⟨setKem state word⟩ : agreement.SecretConversionPending).secret_role = (⟨state⟩ : agreement.SecretConversionPending).secret_role ∧
    (⟨setKem state word⟩ : agreement.EphemeralPending).role = (⟨state⟩ : agreement.EphemeralPending).role ∧
    (⟨setKem state word⟩ : agreement.EncapsulationPending).public_key = (⟨state⟩ : agreement.EncapsulationPending).public_key ∧
    (⟨setKem state word⟩ : agreement.DecapsulationPending).ciphertext = (⟨state⟩ : agreement.DecapsulationPending).ciphertext := by
  cases state.input <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Actual public-key conversion resumption retains the same complete source phase under transient-word evaluation. -/
theorem public_resume (state : agreement.AgreementState) (left right : Array Std.U8 32#usize)
    (reply : core.option.Option (Array Std.U8 32#usize)) :
    phase left <$> (⟨setKem state right⟩ : agreement.PublicConversionPending).resume reply =
      (⟨setKem state left⟩ : agreement.PublicConversionPending).resume reply := by
  cases reply with
  | none =>
    simp only [agreement.PublicConversionPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
    cases state.input <;> rfl
  | some key => rfl

/-- Actual secret-role admission retains the same Server/Beacon branch and every failed conversion. -/
theorem secret_resume (state : agreement.AgreementState) (left right : Array Std.U8 32#usize) (reply : Bool) :
    phase left <$> (⟨setKem state right⟩ : agreement.SecretConversionPending).resume reply =
      (⟨setKem state left⟩ : agreement.SecretConversionPending).resume reply := by
  cases reply with
  | false =>
    simp only [agreement.SecretConversionPending.resume, Bool.false_eq_true, ite_false,
      BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
    cases state.input <;> rfl
  | true =>
    simp only [agreement.SecretConversionPending.resume, ite_true, setKem]
    cases state.input <;> rfl

/-- The actual generated-ephemeral continuation preserves all public fields and the selected transient word. -/
theorem ephemeral_resume (state : agreement.AgreementState) (left right : Array Std.U8 32#usize)
    (reply : core.option.Option (Array Std.U8 32#usize)) :
    phase left <$> (⟨setKem state right⟩ : agreement.EphemeralPending).resume reply =
      (⟨setKem state left⟩ : agreement.EphemeralPending).resume reply := by
  cases reply with
  | none =>
    simp only [agreement.EphemeralPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
    cases state.input <;> rfl
  | some key => rfl

/-- The selected actual encapsulation reply stores exactly its KEM word and the same challenge ciphertext before the next source phase. -/
theorem encapsulation_resume (state : agreement.AgreementState) (left right : Array Std.U8 32#usize)
    (ciphertext : Array Std.U8 1088#usize) :
    phase left <$> (⟨state⟩ : agreement.EncapsulationPending).resume (.Some (ciphertext, right)) =
      (⟨state⟩ : agreement.EncapsulationPending).resume (.Some (ciphertext, left)) := by
  rfl

/-- The selected exact-ciphertext decapsulation reply stores only the same transient word before the actual four-DH continuation. -/
theorem decapsulation_resume (state : agreement.AgreementState) (left right : Array Std.U8 32#usize) :
    phase left <$> (⟨state⟩ : agreement.DecapsulationPending).resume (.Some right) =
      (⟨state⟩ : agreement.DecapsulationPending).resume (.Some left) := by
  rfl

/-- Actual root resumption ends in the same completed or rejected source phase after opaque-word evaluation. -/
theorem root_resume (pending : agreement.RootKdfPending) (word : Array Std.U8 32#usize)
    (reply : core.option.Option (Array Std.U8 32#usize)) :
    phase word <$> pending.resume reply = pending.resume reply := by
  cases reply <;> simp only [BeaconcryptCore.Refinement.KeyAgreement.root_failure_refines,
    BeaconcryptCore.Refinement.KeyAgreement.root_success_refines]
  all_goals cases pending.candidate <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.finish_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.finish_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.dh_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.dh_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.public_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.public_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.secret_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.secret_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.ephemeral_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.ephemeral_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.encapsulation_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.encapsulation_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.decapsulation_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.decapsulation_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.root_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.root_resume

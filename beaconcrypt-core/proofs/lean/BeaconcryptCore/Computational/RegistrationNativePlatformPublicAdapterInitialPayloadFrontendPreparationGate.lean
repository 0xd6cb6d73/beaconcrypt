-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput
/-! The literal completion gate has the same admission, control, candidate and binding for equal-length source applications. Successful owned hash capabilities differ only in application; empty, pin mismatch and occupied/exhausted paths remain actual source refusals. No material service or encryption result is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate
open RegistrationPublicationKernelErasure (mapOk)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput (lookupApplication adApplication)

/-- All original native completion gates retain the same public fields and error control; only successful application data changes. -/
theorem completion (control : pqxdh.ServerState) (current : session.ServerAuthenticationPin)
    (availability : pqxdh.KeyIdAvailability) (agreement : agreement.ServerAgreement)
    (left right : Slice U8) (same : left.val.length = right.val.length) :
    registration.begin_server_completion control current availability agreement right =
      mapOk (adApplication right) <$>
        registration.begin_server_completion control current availability agreement left := by
  have sameEmpty := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.empty left right same
  obtain ⟨empty, emptyRun⟩ : ∃ value, core.slice.Slice.is_empty left = .ok value := ⟨_, rfl⟩
  have rightEmpty : core.slice.Slice.is_empty right = .ok empty := sameEmpty.symm.trans emptyRun
  obtain ⟨matched, matchedRun⟩ := BeaconcryptCore.PanicFreedom.SessionBinding.RegistrationBinding_matches_server_total agreement.binding current
  obtain ⟨prepared, preparedRun⟩ := BeaconcryptCore.PanicFreedom.server_prepare_commit_ok control agreement.pending current.binding availability
  cases empty <;> cases matched <;> cases prepared <;>
    simp only [registration.begin_server_completion, emptyRun, rightEmpty, matchedRun,
      session.ServerAuthenticationPin.impl.binding, preparedRun,
      bind_tc_ok, Bool.false_eq_true, ite_false, ite_true,
      RawCtxMaterialInterpretation.rust_map_ok, mapOk]
  all_goals obtain ⟨bytes, bytesRun, _⟩ := BeaconcryptCore.Refinement.RegistrationAd.pending_transcript_exact agreement.binding (BeaconcryptCore.Refinement.RegistrationAd.serverView ‹pqxdh.ServerRegistrationCandidate›)
  all_goals dsimp only [BeaconcryptCore.Refinement.RegistrationAd.serverView] at bytesRun
  all_goals simp only [pqxdh.ServerRegistrationCandidate.impl.server_identity_public_key,
    pqxdh.ServerRegistrationCandidate.impl.ephemeral_public_key,
    pqxdh.ServerRegistrationCandidate.impl.kem_ciphertext,
    pqxdh.ServerRegistrationCandidate.impl.key_id, bytesRun, bind_tc_ok,
    RawCtxMaterialInterpretation.rust_map_ok, mapOk, adApplication]

/-- The actual occupancy reply is shared and every successful owned hash operand changes only application. -/
theorem resume (lookup : peer.CompletionLookup) (right : Slice U8)
    (same : lookup.application.val.length = right.val.length) (occupied : Bool) :
    (lookupApplication right lookup).resume occupied =
      mapOk (adApplication right) <$> lookup.resume occupied := by
  cases occupied <;> simp only [peer.CompletionLookup.resume, Bool.false_eq_true, ite_false, ite_true, bind_tc_ok]
  all_goals exact completion lookup.control lookup.pin _ lookup.registration.agreement lookup.application right same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate.completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate.completion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate.resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate.resume
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate

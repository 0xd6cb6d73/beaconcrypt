-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.AdapterAuthenticationExtraction.Funs
import BeaconcryptCore.Refinement.RegistrationResponse

/-! Direct deterministic execution of the generated response driver, including the second transcript-AD hash after pinned Server verification. External operations may fail or diverge; successful execution retains their actual replies. Native conformance and cryptographic security remain separate. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Refinement.AdapterResponseAuthentication
open RegistrationResponse
variable [operations : beaconcrypt.auth.Operations]

/-- The final driver tail issues the exact core-selected AD request. -/
def completeAd (stage : registration.BeaconAdHash) := do
  let request ← stage.request
  let digest ← beaconcrypt.auth.execute_hash request
  stage.resume digest

/-- Embeds the post-verification AD-hash result into the adapter result: success is kept and the terminal abort becomes `ResponseFailure.Aborted`. -/
def adResult : core.result.Result registration.AuthenticatedResponse pqxdh.BeaconAborted →
    core.result.Result registration.AuthenticatedResponse beaconcrypt.auth.ResponseFailure
  | .Ok accepted => .Ok accepted
  | .Err aborted => .Err (.Aborted aborted)

/-- All actual replies are forwarded to their matching continuation, in source order; the driver returns the final AD-hash result, with its abort wrapped as `ResponseFailure.Aborted`. -/
theorem replies_forwarded (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket)
    (hashStage : registration.ResponseHash) (hashRequest : registration.HashRequest)
    (digest : core.option.Option (Array Std.U8 64#usize))
    (verificationStage : registration.ResponseMldsaVerification)
    (verificationRequest : registration.MldsaVerificationRequest) (verified : Bool)
    (adStage : registration.BeaconAdHash) (adRequest : registration.HashRequest)
    (adDigest : core.option.Option (Array Std.U8 64#usize))
    (admitted : registration.begin_response_authentication pending packet = ok (.Ok hashStage))
    (requestedHash : hashStage.request = ok hashRequest)
    (hashed : operations.hash hashRequest = ok digest)
    (resumedHash : hashStage.resume digest = ok (.Ok verificationStage))
    (requestedVerification : verificationStage.request = ok verificationRequest)
    (checked : operations.verify verificationRequest = ok verified)
    (resumedVerification : verificationStage.resume verified = ok (.Ok adStage))
    (requestedAd : adStage.request = ok adRequest)
    (hashedAd : operations.hash adRequest = ok adDigest) :
    beaconcrypt.auth.authenticate_response pending packet =
      (do let result ← adStage.resume adDigest; ok (adResult result)) := by
  simp only [beaconcrypt.auth.authenticate_response, admitted,
    requestedHash, beaconcrypt.auth.execute_hash, hashed, resumedHash,
    requestedVerification, beaconcrypt.auth.verify_requested, checked,
    resumedVerification, requestedAd, hashedAd, bind_tc_ok]
  generalize adStage.resume adDigest = result
  cases result with
  | ok value => cases value <;> rfl
  | fail error => rfl
  | div => rfl

/-- Admission rejection does not call either primitive and returns the core rejection, which holds the pending registration, as `ResponseFailure.Rejected`. -/
theorem admission_rejected (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket) (rejected : registration.RejectedResponse)
    (admitted : registration.begin_response_authentication pending packet = ok (.Err rejected)) :
    beaconcrypt.auth.authenticate_response pending packet = ok (.Err (.Rejected rejected)) := by
  simp only [beaconcrypt.auth.authenticate_response, admitted, bind_tc_ok]

/-- A missing or malformed packet is rejected with exactly the input pending registration. -/
theorem missing_packet_rejected (pending : registration.BeaconPending) :
    beaconcrypt.auth.authenticate_response pending .None =
      ok (.Err (.Rejected (rejectedResponse pending))) :=
  admission_rejected pending .None _ rfl

/-- First-hash refusal is a rejection before verification or the AD hash; it returns the stage's pending registration intact. -/
theorem hash_rejected (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket)
    (stage : registration.ResponseHash) (request : registration.HashRequest)
    (admitted : registration.begin_response_authentication pending packet = ok (.Ok stage))
    (requested : stage.request = ok request) (hashed : operations.hash request = ok .None) :
    beaconcrypt.auth.authenticate_response pending packet =
      ok (.Err (.Rejected (rejectedResponse stage.pending))) := by
  simp only [beaconcrypt.auth.authenticate_response, admitted,
    requested, beaconcrypt.auth.execute_hash, hashed,
    (malformed_and_hash_failure_exact pending stage).2, bind_tc_ok]

/-- False verification is a rejection before the final hash; it returns the stage's pending registration intact. -/
theorem verification_result_exact (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket)
    (hashStage : registration.ResponseHash) (hashRequest : registration.HashRequest)
    (digest : core.option.Option (Array Std.U8 64#usize))
    (stage : registration.ResponseMldsaVerification) (request : registration.MldsaVerificationRequest)
    (admitted : registration.begin_response_authentication pending packet = ok (.Ok hashStage))
    (requestedHash : hashStage.request = ok hashRequest) (hashed : operations.hash hashRequest = ok digest)
    (resumedHash : hashStage.resume digest = ok (.Ok stage))
    (requestedVerification : stage.request = ok request) (checked : operations.verify request = ok false) :
    beaconcrypt.auth.authenticate_response pending packet =
      ok (.Err (.Rejected (rejectedResponse stage.pending))) := by
  obtain ⟨_, gate, _⟩ := response_mldsa_gate_exact stage false
  simp only [beaconcrypt.auth.authenticate_response, admitted, requestedHash,
    beaconcrypt.auth.execute_hash, hashed, resumedHash, requestedVerification,
    beaconcrypt.auth.verify_requested, checked, gate, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]

/-- A successful final tail contains an actual Some digest and the completed binding's exact provenance. -/
theorem completeAd_success (stage : registration.BeaconAdHash)
    (accepted : registration.AuthenticatedResponse)
    (success : completeAd stage = ok (.Ok accepted)) :
    accepted.control = stage.pending.control ∧ accepted.packet = stage.packet ∧
      accepted.binding.server_pin = stage.pending.binding.server_pin ∧
      accepted.binding.init_hash = stage.pending.binding.init_hash ∧
      ∃ (request : registration.HashRequest) (digest : Array Std.U8 64#usize),
        stage.request = ok request ∧ operations.hash request = ok (.Some digest) ∧
        RegistrationInputs.hashBytes request = PqxdhRefinement.absBytes stage.input ∧
        accepted.binding.session_transcript_hash = digest ∧
        SessionBinding.registrationConsistent accepted.binding := by
  obtain ⟨request, requested, input⟩ := response_ad_hash_request_exact stage
  simp only [completeAd, requested, beaconcrypt.auth.execute_hash, bind_tc_ok] at success
  cases hashed : operations.hash request <;>
    simp only [hashed, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at success
  case ok digest =>
    cases digest with
    | none => simp [response_ad_hash_none_exact] at success
    | some digest =>
      obtain ⟨result, ran, control, packet, pin, initHash, retained, consistent⟩ :=
        response_ad_hash_some_exact stage digest
      rw [ran] at success
      cases success
      exact ⟨control, packet, pin, initHash, request, digest, requested, hashed,
        input, retained, consistent⟩

/-- Success exposes the actual authenticated transcript and selected AD continuation; no primitive success is assumed. -/
theorem successful_response_trace (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket) (accepted : registration.AuthenticatedResponse)
    (success : beaconcrypt.auth.authenticate_response pending (.Some packet) = ok (.Ok accepted)) :
    ∃ (hashRequest : registration.HashRequest) (digest : Array Std.U8 64#usize)
      (request : registration.MldsaVerificationRequest) (adStage : registration.BeaconAdHash),
      operations.hash hashRequest = ok (.Some digest) ∧ operations.verify request = ok true ∧
      request.public_key = pending.binding.server_pin.public_key ∧ request.signature = packet.signature ∧
      request.context = authentication.SIGNING_CONTEXT ∧
      PqxdhRefinement.absBytes request.input =
        Pqxdh.TranscriptAuth.signatureInput .server (PqxdhRefinement.absBytes digest) ∧
      RegistrationInputs.hashBytes hashRequest =
        Pqxdh.TranscriptAuth.responseTranscript (PqxdhRefinement.absBytes pending.binding.init_hash)
          (TranscriptAuthRefinement.absResponse (responseFields packet)) ∧
      adStage.pending = pending ∧ adStage.packet = packet ∧
      PqxdhRefinement.absBytes adStage.input =
        RegistrationAd.preimage pending.binding (RegistrationAd.responseView packet.public) ∧
      completeAd adStage = ok (.Ok accepted) := by
  obtain ⟨stage, admitted, stagePending, stagePacket, parts, requestedHash, hashBytes⟩ :=
    begin_response_some_exact pending packet
  simp only [beaconcrypt.auth.authenticate_response, admitted,
    requestedHash, beaconcrypt.auth.execute_hash, bind_tc_ok] at success
  cases hashed : operations.hash (.Triple parts) <;>
    simp only [hashed, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at success
  case ok digest =>
    cases digest with
    | none =>
      simp [(malformed_and_hash_failure_exact pending stage).2] at success
    | some digest =>
      obtain ⟨verification, resumedHash, verificationPending, verificationPacket,
        request, requestedVerification, requestFields⟩ := response_hash_some_exact stage digest
      simp only [resumedHash, requestedVerification, beaconcrypt.auth.verify_requested, bind_tc_ok] at success
      cases checked : operations.verify request <;>
        simp only [checked, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at success
      case ok verified =>
        obtain ⟨adStage, gate, adPending, adPacket, adInput⟩ := response_mldsa_gate_exact verification verified
        cases verified with
        | false =>
          simp [gate] at success
        | true =>
          simp only [gate, ↓reduceIte, bind_tc_ok] at success
          have tail : completeAd adStage = ok (.Ok accepted) := by
            obtain ⟨adRequest, requestedAd, _⟩ := response_ad_hash_request_exact adStage
            simp only [requestedAd, bind_tc_ok] at success
            cases hashedAd : operations.hash adRequest <;>
              simp only [hashedAd, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at success
            case ok adDigest =>
            cases adDigest with
            | none => simp [response_ad_hash_none_exact] at success
            | some adDigest =>
              obtain ⟨result, ran, _⟩ := response_ad_hash_some_exact adStage adDigest
              simp only [ran, bind_tc_ok] at success
              simp only [completeAd, requestedAd, beaconcrypt.auth.execute_hash, hashedAd, ran,
                bind_tc_ok]
              simpa using success
          have pendingEq := adPending.trans (verificationPending.trans stagePending)
          have packetEq := adPacket.trans (verificationPacket.trans stagePacket)
          refine ⟨.Triple parts, digest, request, adStage, hashed, checked, ?_, ?_,
            requestFields.2.2.1, requestFields.2.2.2.2, hashBytes, pendingEq, packetEq, ?_, tail⟩
          · simpa only [stagePending] using requestFields.1
          · simpa only [stagePacket] using requestFields.2.1
          · simpa only [verificationPending, verificationPacket, stagePending, stagePacket] using adInput

/-- The consumed pending control, exact pin, retained request hash and packet survive authentication. -/
theorem successful_response_retains_pending_packet (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket) (accepted : registration.AuthenticatedResponse)
    (success : beaconcrypt.auth.authenticate_response pending (.Some packet) = ok (.Ok accepted)) :
    accepted.control = pending.control ∧ accepted.packet = packet ∧
      accepted.binding.server_pin = pending.binding.server_pin ∧
      accepted.binding.init_hash = pending.binding.init_hash := by
  obtain ⟨_, _, _, stage, _, _, _, _, _, _, _, pendingEq, packetEq, _, ran⟩ :=
    successful_response_trace pending packet accepted success
  obtain ⟨control, packet, pin, initHash, _⟩ := completeAd_success stage accepted ran
  simpa only [pendingEq, packetEq] using And.intro control (And.intro packet (And.intro pin initHash))

/-- Successful execution verifies the pinned Server signature and retains the actual AD-hash reply. -/
theorem successful_response_was_verified (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket) (accepted : registration.AuthenticatedResponse)
    (success : beaconcrypt.auth.authenticate_response pending (.Some packet) = ok (.Ok accepted)) :
    ∃ (hashRequest : registration.HashRequest) (digest : Array Std.U8 64#usize)
      (request : registration.MldsaVerificationRequest) (adRequest : registration.HashRequest)
      (adDigest : Array Std.U8 64#usize),
      operations.hash hashRequest = ok (.Some digest) ∧ operations.verify request = ok true ∧
      request.public_key = pending.binding.server_pin.public_key ∧ request.signature = packet.signature ∧
      request.context = authentication.SIGNING_CONTEXT ∧
      PqxdhRefinement.absBytes request.input =
        Pqxdh.TranscriptAuth.signatureInput .server (PqxdhRefinement.absBytes digest) ∧
      operations.hash adRequest = ok (.Some adDigest) ∧
      RegistrationInputs.hashBytes adRequest =
        RegistrationAd.preimage pending.binding (RegistrationAd.responseView packet.public) ∧
      accepted.binding.session_transcript_hash = adDigest ∧
      SessionBinding.registrationConsistent accepted.binding := by
  obtain ⟨hashRequest, digest, request, stage, hashed, checked, pin, signature, context,
    signingInput, _, _, _, input, ran⟩ := successful_response_trace pending packet accepted success
  obtain ⟨_, _, _, _, adRequest, adDigest, _, adHashed, bytes, retained, consistent⟩ :=
    completeAd_success stage accepted ran
  exact ⟨hashRequest, digest, request, adRequest, adDigest, hashed, checked, pin, signature,
    context, signingInput, adHashed, bytes.trans input, retained, consistent⟩

omit operations in
private theorem rejected_outcome {pending : registration.BeaconPending} {Q : pqxdh.BeaconAborted → Prop}
    (rejected : registration.RejectedResponse) (same : rejected.pending = pending) :
    (∀ held : registration.RejectedResponse, beaconcrypt.auth.ResponseFailure.Rejected rejected =
        .Rejected held → held.into_pending = ok pending) ∧
      (∀ aborted : pqxdh.BeaconAborted, beaconcrypt.auth.ResponseFailure.Rejected rejected =
        .Aborted aborted → Q aborted) :=
  ⟨fun _ held => (by cases held; rw [← same]; rfl), fun _ held => (by cases held)⟩

/-- Every failed driver run is classified exactly. A `Rejected` failure carries a rejection whose `into_pending` is the input pending registration, so the Beacon can keep waiting with unchanged state. The only `Aborted` failure is the post-verification AD-hash refusal: a response packet was supplied, its transcript hash succeeded, the Server signature verified under the pinned key, and the AD hash of the stage holding the input pending returned no digest; the abort then carries the pending control's Server key identifier. -/
theorem failure_outcomes (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket) (failure : beaconcrypt.auth.ResponseFailure)
    (failed : beaconcrypt.auth.authenticate_response pending packet = ok (.Err failure)) :
    (∀ rejected : registration.RejectedResponse, failure = .Rejected rejected →
        rejected.into_pending = ok pending) ∧
      (∀ aborted : pqxdh.BeaconAborted, failure = .Aborted aborted →
        aborted = abortedState pending ∧
        ∃ (responsePacket : registration.ResponsePacket) (hashRequest : registration.HashRequest)
          (digest : Array Std.U8 64#usize) (request : registration.MldsaVerificationRequest)
          (adStage : registration.BeaconAdHash) (adRequest : registration.HashRequest),
          packet = .Some responsePacket ∧
          operations.hash hashRequest = ok (.Some digest) ∧ operations.verify request = ok true ∧
          request.public_key = pending.binding.server_pin.public_key ∧
          request.signature = responsePacket.signature ∧
          adStage.pending = pending ∧ adStage.request = ok adRequest ∧
          operations.hash adRequest = ok .None) := by
  cases packet with
  | none =>
    rw [missing_packet_rejected] at failed
    cases failed
    exact rejected_outcome _ rfl
  | some packet =>
    obtain ⟨stage, admitted, stagePending, stagePacket, parts, requestedHash, _⟩ :=
      begin_response_some_exact pending packet
    simp only [beaconcrypt.auth.authenticate_response, admitted,
      requestedHash, beaconcrypt.auth.execute_hash, bind_tc_ok] at failed
    cases hashed : operations.hash (.Triple parts) <;>
      simp only [hashed, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at failed
    case ok digest =>
    cases digest with
    | none =>
      simp only [(malformed_and_hash_failure_exact pending stage).2, bind_tc_ok] at failed
      cases failed
      exact rejected_outcome _ stagePending
    | some digest =>
      obtain ⟨verification, resumedHash, verificationPending, verificationPacket,
        request, requestedVerification, requestFields⟩ := response_hash_some_exact stage digest
      simp only [resumedHash, requestedVerification, beaconcrypt.auth.verify_requested,
        bind_tc_ok] at failed
      cases checked : operations.verify request <;>
        simp only [checked, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at failed
      case ok verified =>
      obtain ⟨adStage, gate, adPending, _, _⟩ := response_mldsa_gate_exact verification verified
      cases verified with
      | false =>
        simp only [gate, Bool.false_eq_true, ↓reduceIte, bind_tc_ok] at failed
        cases failed
        exact rejected_outcome _ (verificationPending.trans stagePending)
      | true =>
        simp only [gate, ↓reduceIte, bind_tc_ok] at failed
        obtain ⟨adRequest, requestedAd, _⟩ := response_ad_hash_request_exact adStage
        simp only [requestedAd, bind_tc_ok] at failed
        cases hashedAd : operations.hash adRequest <;>
          simp only [hashedAd, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at failed
        case ok adDigest =>
        cases adDigest with
        | some adDigest =>
          obtain ⟨_, ran, _⟩ := response_ad_hash_some_exact adStage adDigest
          simp [ran] at failed
        | none =>
          simp only [response_ad_hash_none_exact, bind_tc_ok] at failed
          cases failed
          have pendingEq := adPending.trans (verificationPending.trans stagePending)
          refine ⟨fun _ held => (by cases held), fun aborted held => ?_⟩
          cases held
          refine ⟨by rw [pendingEq], packet, .Triple parts, digest, request, adStage, adRequest, rfl,
            hashed, checked, ?_, ?_, pendingEq, requestedAd, hashedAd⟩
          · simpa only [stagePending] using requestFields.1
          · simpa only [stagePacket] using requestFields.2.1

end BeaconcryptCore.Refinement.AdapterResponseAuthentication

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.replies_forwarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.replies_forwarded

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.admission_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.admission_rejected

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.missing_packet_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.missing_packet_rejected

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.hash_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.hash_rejected

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.verification_result_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.verification_result_exact

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.completeAd_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.completeAd_success

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.successful_response_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.successful_response_trace

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.successful_response_retains_pending_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.successful_response_retains_pending_packet

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.successful_response_was_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.successful_response_was_verified

/-- info: 'BeaconcryptCore.Refinement.AdapterResponseAuthentication.failure_outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterResponseAuthentication.failure_outcomes

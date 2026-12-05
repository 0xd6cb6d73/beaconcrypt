-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationResponseExecutor
import BeaconcryptCore.Computational.RegistrationAgreementMetadata
/-! A reached response authentication success contains the literal pinned ML verification request returning true in the same arbitrary stateful callback interpretation. The current response source performs no Server Ed signature check. Ed/DH seed exposure still participates in material reconstruction; it is not invented as a response signing-authority gate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponseAuthority
open BeaconcryptCore.Refinement
open BeaconcryptCore.Refinement.RegistrationResponse
variable {S : Type}

/-- An actual accepted response checks precisely its pending pin's ML key and packet signature, after the same actual prefix effects; no cache reset, success contract or verifier law is assumed. -/
theorem some_cut (implementation : QueryImpl RegistrationAuthenticationExecutor.Spec (StateT S ProbComp))
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket) (before after : S)
    (authenticated : registration.AuthenticatedResponse)
    (supported : (.ok (.Ok authenticated), after) ∈ support
      ((simulateQ implementation (RegistrationResponseExecutor.begin pending (.Some packet))).run before)) :
    authenticated.control = pending.control ∧ authenticated.packet = packet ∧
    authenticated.binding.server_pin = pending.binding.server_pin ∧ ∃ request middle checkedState,
      request.public_key = pending.binding.server_pin.public_key ∧
      request.signature = packet.signature ∧ request.context = authentication.SIGNING_CONTEXT ∧
      (true, checkedState) ∈ support ((implementation (.mldsa request)).run middle) := by
  obtain ⟨hashState, started, samePending, samePacket, parts, requested, _bytes⟩ := begin_response_some_exact pending packet
  simp only [RegistrationResponseExecutor.begin, started, RegistrationResponseExecutor.continueRejected,
    RegistrationAuthenticationExecutor.continueWith, requested, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨digest, afterHash⟩, _hashed, tail⟩ := supported
  cases digest with
  | none =>
    rw [(malformed_and_hash_failure_exact pending hashState).2] at tail
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at tail
    cases (congrArg Prod.fst tail)
  | some digest =>
    obtain ⟨verificationState, resumed, pendingSame, packetSame, request, requestRun, key, signature, context, _contextBytes, _input⟩ :=
      response_hash_some_exact hashState digest
    simp only [resumed,
      requestRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at tail
    obtain ⟨⟨verified, checkedState⟩, checked, returned⟩ := tail
    obtain ⟨adState, gate, adPending, adPacket, _input⟩ := response_mldsa_gate_exact verificationState verified
    rw [gate] at returned
    cases verified with
    | false =>
      simp only [Bool.false_eq_true, ite_false,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at returned
      cases (congrArg Prod.fst returned)
    | true =>
      obtain ⟨adRequest, adRequestRun, _adInput⟩ := response_ad_hash_request_exact adState
      simp only [ite_true, adRequestRun, simulateQ_bind,
        simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at returned
      obtain ⟨⟨adDigest, afterAdHash⟩, _adHashed, finished⟩ := returned
      cases adDigest with
      | none =>
        rw [response_ad_hash_none_exact] at finished
        simp only [RegistrationResponseExecutor.adResult_map_ok, RegistrationResponseExecutor.adResult,
          simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at finished
        cases (congrArg Prod.fst finished)
      | some adDigest =>
        obtain ⟨accepted, finish, control, acceptedPacket, pin, _initHash, _digest, _consistent⟩ :=
          response_ad_hash_some_exact adState adDigest
        rw [finish] at finished
        simp only [RegistrationResponseExecutor.adResult_map_ok, RegistrationResponseExecutor.adResult,
          simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at finished
        have same := core.result.Result.Ok.inj (RustM.ok.inj (congrArg Prod.fst finished))
        subst authenticated
        refine ⟨?_, ?_, ?_, request, afterHash, checkedState,
          key.trans (congrArg (fun value : registration.BeaconPending => value.binding.server_pin.public_key) samePending),
          signature.trans (congrArg (fun value : registration.ResponsePacket => value.signature) samePacket), context, ?_⟩
        · simpa only [adPending, pendingSame, samePending] using control
        · simpa only [adPacket, packetSame, samePacket] using acceptedPacket
        · simpa only [adPending, pendingSame, samePending] using pin
        · exact checked

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponseAuthority

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponseAuthority.some_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponseAuthority.some_cut

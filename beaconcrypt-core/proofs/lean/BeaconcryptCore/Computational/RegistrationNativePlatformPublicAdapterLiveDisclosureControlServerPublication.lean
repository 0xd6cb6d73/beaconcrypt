-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases
/-! Actual Server response signing and dynamic source encoding for the successful control. The immutable ML credential is selected by the literal request public-key gate, and complete Native/World/platform states are retained. No authentication-security or completed-publication premise is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix (Local)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reservePackets)
variable {n : Nat}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "owned" => RegistrationNativeMldsa.owned source credential
local notation "outgoing" => RegistrationNativePlatformServerCompletion.outgoing coins owned
local notation "encode" => RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets)

/-- The actual owned-signature request returns its original complete signature and actual signing journal. -/
theorem sign (request : registration.MldsaSigningRequest) (payload : MldsaTranscriptAuth.Payload)
    (digest : CtxRomAuth.CtxDigest) (matching : request.public_key = credential.publicKey) (before : Local (n := n)) :
    ∃ after, (outgoing (.sign request payload digest)).run before = pure (.Some signature.to_slice, after) := by
  unfold RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformServerCompletion.liftNative
    RegistrationNativePlatformServerCompletion.nativeOutgoing RegistrationWorldSigning.outgoing
  dsimp only [StateT.run]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.owned request matching]
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run_pure, pure_bind,
    map_pure, simulateQ_pure]
  exact ⟨_, rfl⟩

def message (pending : registration.ServerResponseReady) : registration.SignedResponseView :=
  ⟨pending.candidate.server_identity_public_key, pending.candidate.ephemeral_public_key,
    pending.candidate.kem_ciphertext, pending.candidate.key_id, pending.ciphertext, pending.signature⟩

/-- Literal dynamic response serialization and publication succeed on the actual small ciphertext. -/
theorem ready (pending : registration.ServerResponseReady) (small : pending.ciphertext.val.length ≤ 100)
    (before : Local (n := n)) :
    ∃ published, (RegistrationNativePlatformServerPublication.ready encode pending).run before =
      pure (.ok (.Ok published), before) ∧ published.kernel = pending.kernel ∧ published.control = pending.candidate.next_state := by
  have viewed : pending.message = .ok (message pending) := rfl
  rw [RegistrationNativePlatformServerPublication.ready_run, viewed]
  simp only [RegistrationNativePlatformSourceBuild.encode, StateT.run_lift,
    RegistrationNativePlatformSourceCompletion.encodeWith,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.response_write (message pending) small,
    pure_bind, RegistrationPublication.server_publication_refines, bind_tc_ok]
  exact ⟨_, rfl, rfl, rfl⟩

/-- The actual owned ML request, exact-width signature gate and dynamic response writer complete together. -/
theorem signing (pending : registration.ServerResponseSigning) (payload : MldsaTranscriptAuth.Payload)
    (digest : CtxRomAuth.CtxDigest) (matching : pending.binding.server_pin.public_key = credential.publicKey)
    (small : pending.ciphertext.val.length ≤ 100) (before : Local (n := n)) (previous : Unit)
    (result : (RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)) × Local (n := n)) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformServerPublication.signing outgoing encode payload digest pending).run before).run previous)) :
    ∃ published, result.1.1 = .ok (.Ok published) ∧ published.kernel = pending.kernel ∧ published.control = pending.candidate.next_state := by
  have requested : pending.request = .ok ⟨pending.binding.server_pin.public_key, .Server, pending.input, authentication.SIGNING_CONTEXT⟩ := rfl
  simp only [RegistrationNativePlatformServerPublication.signing, requested,
    RegistrationNativePlatformServerPublication.continueWith, StateT.run_bind] at supported
  obtain ⟨after, actual⟩ := sign ⟨pending.binding.server_pin.public_key, .Server, pending.input, authentication.SIGNING_CONTEXT⟩ payload digest matching before
  rw [actual] at supported
  obtain ⟨reply, resumed, retained⟩ := RegistrationPublication.server_signature_admission_refines pending signature.to_slice
  cases reply with
  | Err refused =>
    exact False.elim (retained.2 (by exact signature.property))
  | Ok next =>
    obtain ⟨candidate, _binding, kernel, ciphertext, _signature, _length⟩ := retained
    simp only [StateT.run_pure, pure_bind, resumed, RegistrationNativePlatformServerPublication.continueResult] at supported
    obtain ⟨published, ended, actualKernel, actualControl⟩ := ready next (by simpa only [ciphertext] using small) after
    rw [ended] at supported
    simp only [StateT.run_pure, mem_support_pure_iff] at supported
    exact ⟨published, congrArg (fun value => value.1.1) supported, actualKernel.trans kernel,
      actualControl.trans (congrArg pqxdh.ServerRegistrationCandidate.next_state candidate)⟩

/-- Every supported complete actual Server response hash/sign/write publication succeeds, preserving its source-owned kernel and committed control. -/
theorem program (pending : registration.ServerResponseHash)
    (matching : pending.binding.server_pin.public_key = credential.publicKey)
    (small : pending.ciphertext.val.length ≤ 100) (before : Local (n := n)) (previous : Unit)
    (result : (RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)) × Local (n := n)) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformServerPublication.program outgoing encode pending).run before).run previous)) :
    ∃ published, result.1.1 = .ok (.Ok published) ∧ published.kernel = pending.kernel ∧ published.control = pending.candidate.next_state := by
  obtain ⟨request, requested, _bytes⟩ := RegistrationPublication.server_hash_request_refines pending
  simp only [RegistrationNativePlatformServerPublication.program, requested,
    RegistrationNativePlatformServerPublication.continueWith, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨hashed, _called, continued⟩ := supported
  obtain ⟨next, resumed, candidate, binding, kernel, ciphertext, _input, _requested⟩ :=
    RegistrationPublication.server_response_hash_refines pending (RegistrationAuthenticationShared.digestArray hashed.1.1)
  simp only [resumed, RegistrationNativePlatformServerPublication.continueResult] at continued
  obtain ⟨published, returned, actualKernel, actualControl⟩ := signing next _ hashed.1.1
    (by simpa only [binding] using matching) (by simpa only [ciphertext] using small) hashed.1.2 hashed.2 result continued
  exact ⟨published, returned, actualKernel.trans kernel,
    actualControl.trans (congrArg pqxdh.ServerRegistrationCandidate.next_state candidate)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.sign

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.signing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.signing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.program

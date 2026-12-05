-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! The stronger live-disclosure control follows the actual typed incoming parser, the initial hash and all three Ed verification stages on its same published tuple. Its deliberately insecure verifier asserts no authentication security; these are exact source-support and parser-coupling laws without a whole-run success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncomingReceipt
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard
variable (hmac : HmacSha512)



open PqxdhRefinement
open RegistrationAuthenticationExecutor (execute step edge continueWith)
open RegistrationWorldAuthentication (callbacks)
open RegistrationAuthenticationFlow (Event)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming (Successful verify_ed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress
variable {n : Nat}
attribute [local irreducible] registration.InitEd25519Verification.resume registration.InitHash.resume
  registration.begin_init_authentication

private theorem ed_step (fuel : Nat) (pending : registration.InitEd25519Verification)
    (request : registration.Ed25519VerificationRequest) (reply : core.option.Option (Slice U8))
    (after : registration.InitAuthentication) (requested : pending.request = .ok request)
    (opened : RegistrationAuthenticationShared.verifyEd25519 (crypto hmac) request = reply)
    (resumed : pending.resume reply = .ok after)
    (rest : ∀ result, result ∈ support (simulateQ (callbacks (n := n) (crypto hmac) source.verify) (execute fuel after)) → Successful result)
    (result : RustM (List Event × registration.InitAuthentication))
    (supported : result ∈ support (simulateQ (callbacks (n := n) (crypto hmac) source.verify)
      (execute (fuel + 1) (.Ed25519VerificationRequested pending)))) : Successful result := by
  rw [execute] at supported
  simp only [step, continueWith, requested, simulateQ_bind, simulateQ_spec_query, callbacks, opened,
    bind_assoc, pure_bind, resumed, edge, mem_support_bind_iff] at supported
  obtain ⟨returned, reached, final⟩ := supported
  obtain ⟨events, accepted, normal⟩ := rest returned reached
  rw [normal] at final
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at final
  exact ⟨_, accepted, final⟩

/-- The literal incoming controller accepts the same tagged, validated typed packet after its actual hash and three Ed checks. -/
theorem begin_success (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (tag : packet.identity_key.val[0]! = pqxdh.SIGN_TYPE_ED25519)
    (pq : Std.Array U8 1185#usize) (pre one : Std.Array U8 34#usize)
    (pqSuffix : packet.pq_key.val.drop 64 = pq.val) (preSuffix : packet.pre_key.val.drop 64 = pre.val)
    (oneSuffix : packet.one_time_key.val.drop 64 = one.val) (classical : pqxdh.VerifiedInitKex)
    (valid : pqxdh.validate_init_kex ⟨packet.identity_key, pre, one, pq⟩ = .ok (.Ok classical))
    (result : RustM (List Event × registration.InitAuthentication))
    (supported : result ∈ support (RegistrationWorldAuthentication.program (n := n) (crypto hmac) source.verify pin packet)) : Successful result := by
  obtain ⟨initial, begun, fields, _pin, _input⟩ := RegistrationAuthentication.begin_init_exact pin packet
  have request : initial.request = .ok (.Single initial.input.to_slice) := rfl
  simp only [RegistrationWorldAuthentication.program, RegistrationAuthenticationExecutor.begin, begun, continueWith] at supported
  rw [execute] at supported
  simp only [step, continueWith, request, simulateQ_bind, simulateQ_spec_query, callbacks,
    bind_assoc, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actualDigest, _hashed, continued⟩ := supported
  obtain ⟨state, resumed, outcome⟩ := RegistrationAuthentication.init_hash_resume_refines initial (RegistrationAuthenticationShared.digestArray actualDigest)
  cases state with
  | Rejected =>
      simp only [RegistrationAuthentication.initHashOutcome, fields, RegistrationAuthentication.ownedFields] at outcome
      exact False.elim (outcome tag)
  | HashRequested value => cases outcome
  | Accepted value => cases outcome
  | Ed25519VerificationRequested first =>
      obtain ⟨_tag, sameFields, _samePin, _sameHash, stage, _public⟩ := outcome
      have packetFields : first.state.fields = RegistrationAuthentication.ownedFields packet := sameFields.trans fields
      have pqMatch : pq.val = (RegistrationAuthentication.edSignedBytes first).drop 64 := by
        simp only [RegistrationAuthentication.edSignedBytes, stage, packetFields, RegistrationAuthentication.ownedFields]
        exact pqSuffix.symm
      let second := {first with stage := registration.SignedKeyStage.PreKey, pq_key := pq}
      let third := {second with stage := registration.SignedKeyStage.OneTimeKey, pre_key := pre}
      have firstRun := pq_step first pq stage pqMatch
      have preMatch : pre.val = (RegistrationAuthentication.edSignedBytes second).drop 64 := by
        simp only [RegistrationAuthentication.edSignedBytes, second, packetFields, RegistrationAuthentication.ownedFields]
        exact preSuffix.symm
      have secondRun := pre_step second pre rfl preMatch
      have oneMatch : one.val = (RegistrationAuthentication.edSignedBytes third).drop 64 := by
        simp only [RegistrationAuthentication.edSignedBytes, third, second, packetFields, RegistrationAuthentication.ownedFields]
        exact oneSuffix.symm
      have valid' : pqxdh.validate_init_kex ⟨third.state.fields.identity_key, third.pre_key, one, third.pq_key⟩ = .ok (.Ok classical) := by
        simpa only [third, second, packetFields, RegistrationAuthentication.ownedFields] using valid
      obtain ⟨accepted, thirdRun⟩ := one_step third one rfl oneMatch classical valid'
      rw [resumed] at continued
      simp only [edge, simulateQ_bind, mem_support_bind_iff] at continued
      obtain ⟨rest, reached, final⟩ := continued
      obtain ⟨pqRequest, pqRequested, _pqKey, pqSigned, _pqLong⟩ := RegistrationAuthentication.init_ed_request_exact first
      obtain ⟨preRequest, preRequested, _preKey, preSigned, _preLong⟩ := RegistrationAuthentication.init_ed_request_exact second
      obtain ⟨oneRequest, oneRequested, _oneKey, oneSigned, _oneLong⟩ := RegistrationAuthentication.init_ed_request_exact third
      have pqOpened := verify_ed hmac pqRequest pq (by rw [pqSigned]; simp [RegistrationAuthentication.edSignedBytes, stage, packetFields, RegistrationAuthentication.ownedFields]) (by rw [pqSigned]; exact pqMatch.symm)
      have preOpened := verify_ed hmac preRequest pre (by rw [preSigned]; simp [RegistrationAuthentication.edSignedBytes, second, packetFields, RegistrationAuthentication.ownedFields]) (by rw [preSigned]; exact preMatch.symm)
      have oneOpened := verify_ed hmac oneRequest one (by rw [oneSigned]; simp [RegistrationAuthentication.edSignedBytes, third, second, packetFields, RegistrationAuthentication.ownedFields]) (by rw [oneSigned]; exact oneMatch.symm)
      have success : Successful rest := by
        apply ed_step hmac 3 first pqRequest (.Some pq.to_slice) (.Ed25519VerificationRequested second) pqRequested pqOpened firstRun _ rest reached
        intro next reachedNext
        apply ed_step hmac 2 second preRequest (.Some pre.to_slice) (.Ed25519VerificationRequested third) preRequested preOpened secondRun _ next reachedNext
        intro next reachedNext
        apply ed_step hmac 1 third oneRequest (.Some one.to_slice) (.Accepted accepted) oneRequested oneOpened thirdRun _ next reachedNext
        intro next reachedNext
        simp only [execute, step] at reachedNext
        exact ⟨_, accepted, reachedNext⟩
      obtain ⟨events, accepted, normal⟩ := success
      rw [normal] at final
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at final
      exact ⟨_, accepted, final⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncomingReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncomingReceipt.begin_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncomingReceipt.begin_success

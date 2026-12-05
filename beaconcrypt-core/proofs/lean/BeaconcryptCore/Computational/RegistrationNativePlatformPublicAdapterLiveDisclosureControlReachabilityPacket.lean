-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncomingReceipt
import BeaconcryptCore.Computational.PqxdhDeploymentPublishedTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! The stronger live-disclosure control follows the actual typed incoming parser, the request hash and all three Ed verification stages on its same published tuple. Its deliberately insecure verifier asserts no authentication security; these are exact source-support and parser-coupling laws without a whole-run success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket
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
open PqxdhEd25519EufCma
attribute [local irreducible] RegistrationWorldAuthentication.program registration.begin_init_authentication
  registration.InitHash.resume registration.InitEd25519Verification.resume

/-- Public identity decoding fixes the actual source algorithm tag; no key injectivity or signing hypothesis is used. -/
theorem identity_tag (packet : registration.InitPacket) (identity : Ed25519PublicKey)
    (parsed : parseIdentity (absBytes packet.identity_key) = some identity) :
    packet.identity_key.val[0]! = pqxdh.SIGN_TYPE_ED25519 := by
  have bytes := (parseIdentity_eq_some_iff _ _).1 parsed
  have head := congrArg (fun values : Pqxdh.Bytes => values[0]!) bytes
  apply absByte_injective
  simpa [absBytes, absByte, encodedIdentity, Pqxdh.tagSig, pqxdh.SIGN_TYPE_ED25519] using head

/-- The existing public unsigned-tuple parser yields the exact fixed-width source validator and all three literal attached suffixes. -/
theorem validated (packet : registration.InitPacket) (identity : Ed25519PublicKey) (keys : Phase1KeyTuple)
    (identityRead : parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys) :
    ∃ (pq : Std.Array U8 1185#usize) (pre one : Std.Array U8 34#usize) (classical : pqxdh.VerifiedInitKex),
      packet.pq_key.val.drop 64 = pq.val ∧ packet.pre_key.val.drop 64 = pre.val ∧ packet.one_time_key.val.drop 64 = one.val ∧
      pqxdh.validate_init_kex ⟨packet.identity_key, pre, one, pq⟩ = .ok (.Ok classical) := by
  have tuple : (do
      let pre ← parsePrekeyMessage ((absBytes packet.pre_key).drop 64)
      let one ← parseOneTimeMessage ((absBytes packet.one_time_key).drop 64)
      let pq ← parsePqMessage ((absBytes packet.pq_key).drop 64)
      pure (Phase1KeyTuple.mk pre one pq)) = some keys := by
    simp only [PqxdhDeploymentPublishedTuple.candidateTuple, RegistrationRootInput.candidate,
      splitAttachedSignature, absBytes, List.length_map, Std.Array.length_eq] at tupleRead
    exact tupleRead
  have parsed : PqxdhHeadlineBridges.parsedBytes (absBytes packet.identity_key)
      ((absBytes packet.pre_key).drop 64) ((absBytes packet.one_time_key).drop 64) ((absBytes packet.pq_key).drop 64) =
        some (identity, keys) := by
    unfold PqxdhHeadlineBridges.parsedBytes
    rw [identityRead]
    have paired := congrArg (fun answer => (fun value => (identity, value)) <$> answer) tuple
    simpa [map_bind] using paired
  obtain ⟨fields, classical, identityBytes, preBytes, oneBytes, pqBytes, valid, _typed⟩ :=
    (PqxdhHeadlineBridges.parsedBytes_accept_iff _ _ _ _ (identity, keys)).1 parsed
  have sameIdentity : fields.identity_key = packet.identity_key := PqxdhSurface.bytes_eq_of_abs_eq identityBytes
  refine ⟨fields.pq_key, fields.prekey, fields.one_time_key, classical, ?_, ?_, ?_, ?_⟩
  · apply List.map_injective_iff.mpr absByte_injective
    simpa only [absBytes, List.map_drop] using pqBytes.symm
  · apply List.map_injective_iff.mpr absByte_injective
    simpa only [absBytes, List.map_drop] using preBytes.symm
  · apply List.map_injective_iff.mpr absByte_injective
    simpa only [absBytes, List.map_drop] using oneBytes.symm
  · have shape : (⟨packet.identity_key, fields.prekey, fields.one_time_key, fields.pq_key⟩ : pqxdh.InitKex) = fields := by
      rw [← sameIdentity]
    rw [shape]
    exact valid

/-- For this concrete source, the literal full incoming authentication accepts the same publicly decoded tuple. -/
theorem authenticate (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (identity : Ed25519PublicKey) (keys : Phase1KeyTuple)
    (identityRead : parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    {n : Nat} (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication))
    (supported : result ∈ support (RegistrationWorldAuthentication.program (n := n) (crypto hmac) source.verify pin packet)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming.Successful result := by
  obtain ⟨pq, pre, one, classical, pqSuffix, preSuffix, oneSuffix, valid⟩ := validated packet identity keys identityRead tupleRead
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncomingReceipt.begin_success hmac pin packet
    (identity_tag packet identity identityRead) pq pre one pqSuffix preSuffix oneSuffix classical valid result supported

/-- The existing broad public accepted-key test succeeds on precisely this concrete source's decoded identity and unsigned tuple. -/
theorem accepted_keys (packet : registration.InitPacket) (identity : Ed25519PublicKey) (keys : Phase1KeyTuple)
    (identityRead : parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys) :
    PqxdhDeploymentTranscript.acceptedKeys (crypto hmac) (RegistrationRootInput.candidate packet) = some (identity, keys) := by
  have tuple : (do
      let pre ← parsePrekeyMessage ((absBytes packet.pre_key).drop 64)
      let one ← parseOneTimeMessage ((absBytes packet.one_time_key).drop 64)
      let pq ← parsePqMessage ((absBytes packet.pq_key).drop 64)
      pure (Phase1KeyTuple.mk pre one pq)) = some keys := by
    simp only [PqxdhDeploymentPublishedTuple.candidateTuple, RegistrationRootInput.candidate,
      splitAttachedSignature, absBytes, List.length_map, Std.Array.length_eq] at tupleRead
    exact tupleRead
  have opened : ∀ signed : Pqxdh.Bytes, 64 ≤ signed.length →
      (crypto hmac).verify identity.toList signed = some (signed.drop 64) := by
    intro signed long
    change (if identity.toList.length = 32 then
      if 64 ≤ signed.length then some (signed.drop 64) else none else none) = _
    rw [ite_eq_left (List.Vector.toList_length identity), ite_eq_left long]
  have pqOpened := opened (absBytes packet.pq_key) (by simp)
  have preOpened := opened (absBytes packet.pre_key) (by simp)
  have oneOpened := opened (absBytes packet.one_time_key) (by simp)
  simp only [PqxdhDeploymentTranscript.acceptedKeys, PqxdhJointPhase1Reports.sourceAccept,
    RegistrationRootInput.candidate, identityRead, Option.bind_eq_bind, Option.bind_some,
    pqOpened, preOpened, oneOpened]
  have paired := congrArg (fun answer => (fun value => (identity, value)) <$> answer) tuple
  simpa [map_bind] using paired

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.identity_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.identity_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.validated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.validated
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.authenticate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.authenticate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.accepted_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.accepted_keys

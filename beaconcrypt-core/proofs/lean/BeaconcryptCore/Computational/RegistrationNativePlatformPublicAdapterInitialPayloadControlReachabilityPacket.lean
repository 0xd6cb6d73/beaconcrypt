-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityIncomingReceipt
import BeaconcryptCore.Computational.PqxdhDeploymentPublishedTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard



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
    (supported : result ∈ support (RegistrationWorldAuthentication.program (n := n) crypto source.verify pin packet)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityIncoming.Successful result := by
  obtain ⟨pq, pre, one, classical, pqSuffix, preSuffix, oneSuffix, valid⟩ := validated packet identity keys identityRead tupleRead
  exact RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityIncomingReceipt.begin_success pin packet
    (identity_tag packet identity identityRead) pq pre one pqSuffix preSuffix oneSuffix classical valid result supported

/-- The existing broad public accepted-key test succeeds on precisely this concrete source's decoded identity and unsigned tuple. -/
theorem accepted_keys (packet : registration.InitPacket) (identity : Ed25519PublicKey) (keys : Phase1KeyTuple)
    (identityRead : parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys) :
    PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate packet) = some (identity, keys) := by
  have tuple : (do
      let pre ← parsePrekeyMessage ((absBytes packet.pre_key).drop 64)
      let one ← parseOneTimeMessage ((absBytes packet.one_time_key).drop 64)
      let pq ← parsePqMessage ((absBytes packet.pq_key).drop 64)
      pure (Phase1KeyTuple.mk pre one pq)) = some keys := by
    simp only [PqxdhDeploymentPublishedTuple.candidateTuple, RegistrationRootInput.candidate,
      splitAttachedSignature, absBytes, List.length_map, Std.Array.length_eq] at tupleRead
    exact tupleRead
  have opened : ∀ signed : Pqxdh.Bytes, 64 ≤ signed.length →
      crypto.verify identity.toList signed = some (signed.drop 64) := by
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.identity_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.identity_tag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.validated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.validated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.authenticate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.authenticate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.accepted_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.accepted_keys

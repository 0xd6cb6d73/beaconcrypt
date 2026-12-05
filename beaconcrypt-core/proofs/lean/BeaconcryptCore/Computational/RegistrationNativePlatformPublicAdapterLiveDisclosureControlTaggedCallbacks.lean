-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityNativeTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeBundleFields
/-! Actual tagged Create and Bundle supply the same generated owner, full serialized public Init and mandatory parser inputs while preserving the Server's one-use ownership coordinates. Each local tree equality is derived from its literal source callbacks, without a whole-profile equality or a supplied successful packet. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup checks representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership (image)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "reservePackets" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
private theorem packets : reservePackets = RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.reservePackets := rfl

/-- Literal Create returns the actual generated owner at its fresh public handle and keeps all Server ownership fields. -/
theorem create (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native) (previous : Unit) (result : (RustM (Option Nat) × Native) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.create edPin mlPin keyId))).run before).run previous)) :
    ∃ owner, result.1.1 = .ok (some before.beacons.length) ∧
      result.1.2.beacons[before.beacons.length]? = some owner ∧ owner.phase = .fresh ∧
      owner.pin.binding = ⟨edPin, keyId⟩ ∧ owner.pin.public_key = mlPin ∧ image result.1.2 = image before := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.typed_create] at supported
  change result ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
    (RegistrationNativeExperiment.beacon (setup hmac) checks (representation hmac) created
      (RegistrationNativeBeaconFrontend.create (setup hmac) source edPin mlPin keyId))).run before).run previous) at supported
  obtain ⟨owner, reply, present, phase, binding, publicKey⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBirth.platform_birth hmac coins created edPin mlPin keyId before previous result supported
  exact ⟨owner, reply, present, phase, binding, publicKey,
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership.platform (setup hmac) checks (representation hmac) coins created _ before previous result supported⟩

/-- The same genuinely fresh owner reaches its actual full dynamic Bundle reply, preserving replay and session ownership. -/
theorem bundle (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (before : Native)
    (present : before.beacons[index]? = some owner) (fresh : owner.phase = .fresh)
    (previous : Unit) (result : (RustM (Option Pqxdh.Bytes) × Native) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.bundle index))).run before).run previous)) :
    (∃ raw, result.1.1 = .ok (some raw)) ∧ image result.1.2 = image before := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle] at supported
  change result ∈ support (((RegistrationNativePlatformExperiment.bundle coins (setup hmac) checks (representation hmac) created source writer index).run before).run previous) at supported
  rw [packets, RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.bundle] at supported
  have original := RegistrationNativePlatformHashReceipt.native_support coins _ _ previous result.2 supported
  exact ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.native_success hmac created index owner before present fresh result.1 original,
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership.platform (setup hmac) checks (representation hmac) coins created _ before previous result supported⟩

/-- Actual successful Bundle bytes internally supply their exact source Init, public identity/tuple parsers and complete wire length. -/
theorem published (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (index : Nat) (before after : Native) (previous next : Unit) (raw : Pqxdh.Bytes)
    (supported : ((.ok (some raw), after), next) ∈ support (((implementation sharedTag hmac created owned (.inr (.bundle index))).run before).run previous)) :
    ∃ packet identity keys, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧ raw.length = 1490 := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle] at supported
  change ((.ok (some raw), after), next) ∈ support
    (((RegistrationNativePlatformExperiment.bundle coins (setup hmac) checks (representation hmac) created source writer index).run before).run previous) at supported
  obtain ⟨owner, packet, _found, decoded, _prekey, identity⟩ := RegistrationNativePlatformNativeBundleFields.bundle
    coins (setup hmac) checks (representation hmac) created reservePackets index before after previous next raw supported
  obtain ⟨tupleOwner, scalar, _tupleOwner, tuple⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityNativeTuple.bundle
    coins (setup hmac) checks (representation hmac) created reservePackets index before after previous next raw supported
  have candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativePlatformConcreteSource.wire) raw = some (RegistrationRootInput.candidate packet) := by
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, decoded, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [candidate, Option.bind_some] at tuple
  exact ⟨packet, ((setup hmac).joint.publicKeys owner.identitySeed).ed25519,
    ⟨PqxdhPhase2InputBytes.word tupleOwner.prekeyPublic, (setup hmac).dh.publicKey scalar, tupleOwner.kemPublic⟩,
    decoded, identity, tuple, RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.bundle_size hmac coins created index before after previous next raw (by simpa only [packets] using supported)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published

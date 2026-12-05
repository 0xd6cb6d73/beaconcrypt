-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeIdentityEdProgress
import BeaconcryptCore.Computational.RegistrationRawSealBridge
/-! The stronger live-disclosure control runs the actual hash, owned-signature and current packet-writer stages for its variable source identity. These exact support laws establish successful publication without a whole-method premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPublication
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
open RegistrationNativeBeaconFrontend (Trusted)
open RegistrationBeaconInitExecutor (Spec Result)
variable {n : Nat}
attribute [local irreducible] registration.BeaconInitHash.resume registration.BeaconEd25519Signing.resume

open Classical in
noncomputable def callbacks (identity : PqxdhJointIdentity.IdentitySeed) : QueryImpl Spec (OracleComp (Trusted n Unit))
  | .inl (.hash request) => (Trusted n Unit).query (.inl (.inr (.hash (RegistrationInputs.hashBytes request))))
  | .inl (.sign _ _ _) => pure .None
  | .inr request => if request.public_key = PqxdhRootTableInitialization.rootArray ((setup hmac).joint.publicKeys identity).ed25519 then
      pure (RegistrationAuthenticationShared.openedBytes (some (((setup hmac).joint.sign identity
        (TranscriptAuthParts.absSlice request.message)).toList ++ TranscriptAuthParts.absSlice request.message)))
    else pure .None

def Keys (identity : PqxdhJointIdentity.IdentitySeed) (state : registration.BeaconInitState) : Prop :=
  state.beacon_identity = PqxdhRootTableInitialization.rootArray ((setup hmac).joint.publicKeys identity).ed25519

def Successful (result : RustM (Result Pqxdh.Bytes)) : Prop := ∃ published, result = .ok (.Ok published)

/-- The exact current wire encoder makes every reached source Ready publication succeed, without expanding its serializer. -/
theorem ready_success (identity : PqxdhJointIdentity.IdentitySeed) (pending : registration.BeaconInitReady)
    (result : RustM (Result Pqxdh.Bytes))
    (supported : result ∈ support (simulateQ (callbacks (n := n) hmac identity)
      (RegistrationBeaconInitExecutor.ready RegistrationNativeConcreteCodec.wire.encodeInit pending))) : Successful result := by
  have message : pending.message = .ok (⟨RegistrationSigningContinuations.retainedFields pending.state⟩ : registration.InitView) := rfl
  simp only [RegistrationBeaconInitExecutor.ready, RegistrationBeaconInitExecutor.continueWith, message,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded,
    simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
  exact ⟨_, supported⟩

/-- Every actual returned Init digest continues to the same actual hash and successful current publication. -/
theorem hash_success (identity : PqxdhJointIdentity.IdentitySeed) (pending : registration.BeaconInitHash)
    (result : RustM (Result Pqxdh.Bytes))
    (supported : result ∈ support (simulateQ (callbacks (n := n) hmac identity)
      (RegistrationBeaconInitExecutor.fromHash RegistrationNativeConcreteCodec.wire.encodeInit pending))) : Successful result := by
  have request : pending.request = .ok (.Single pending.input.to_slice) := rfl
  simp only [RegistrationBeaconInitExecutor.fromHash, RegistrationBeaconInitExecutor.continueWith, request,
    simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
  obtain ⟨digest, _hashed, continued⟩ := supported
  obtain ⟨ready, resumed, _state, _initHash, _message, _requested, _fields⟩ :=
    RegistrationSigningContinuations.beacon_init_hash_some_exact pending (RegistrationAuthenticationShared.digestArray digest)
  rw [resumed] at continued
  exact ready_success hmac identity ready result continued


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPublication.ready_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPublication.ready_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPublication.hash_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPublication.hash_success

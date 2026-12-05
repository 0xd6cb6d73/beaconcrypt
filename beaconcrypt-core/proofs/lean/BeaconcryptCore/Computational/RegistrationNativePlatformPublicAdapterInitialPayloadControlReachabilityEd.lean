-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeIdentityEdProgress
import BeaconcryptCore.Computational.RegistrationRawSealBridge
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd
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
open RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublication
open RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases (prekey one_time pq_key)
open RegistrationBeaconInitExecutor (Spec Result)
variable {n : Nat}
attribute [local irreducible] registration.BeaconInitHash.resume registration.BeaconEd25519Signing.resume

/-- The actual concrete attached signer returns the full signature-plus-message at the original selected key. -/
theorem reply (identity : PqxdhJointIdentity.IdentitySeed) (pending : registration.BeaconEd25519Signing)
    (keys : Keys identity pending.state) (request : registration.Ed25519SigningRequest)
    (requested : pending.request = .ok request) :
    callbacks (n := n) identity (.inr request) = pure (RegistrationAuthenticationShared.openedBytes
      (some (List.replicate 64 0 ++ TranscriptAuthParts.absSlice request.message))) := by
  obtain ⟨actual, got, publicKey, _role, _message⟩ := RegistrationSigning.ed_request_exact pending
  cases RustM.ok.inj (got.symm.trans requested)
  have matched := publicKey.trans keys
  simp only [callbacks, ite_eq_left matched]
  rfl

private theorem message (pending : registration.BeaconEd25519Signing) (request : registration.Ed25519SigningRequest)
    (requested : pending.request = .ok request) :
    TranscriptAuthParts.absSlice request.message = (RegistrationSigning.signingMessageValues pending).map absByte := by
  obtain ⟨actual, got, _public, _role, bytes⟩ := RegistrationSigning.ed_request_exact pending
  cases RustM.ok.inj (got.symm.trans requested)
  exact congrArg (List.map absByte) bytes

/-- The last actual attached-signature stage reaches the request hash and current source writer. -/
theorem pq_success (identity : PqxdhJointIdentity.IdentitySeed) (pending : registration.BeaconEd25519Signing)
    (stage : pending.stage = .PqKey) (keys : Keys identity pending.state) (result : RustM (Result Pqxdh.Bytes))
    (supported : result ∈ support (simulateQ (callbacks (n := n) identity)
      (RegistrationBeaconInitExecutor.fromEd RegistrationNativeConcreteCodec.wire.encodeInit pending))) : Successful result := by
  obtain ⟨request, requested, _public, _role, _bytes⟩ := RegistrationSigning.ed_request_exact pending
  have signedReply := reply (n := n) identity pending keys request requested
  have bytes : TranscriptAuthParts.absSlice request.message = absBytes pending.state.started.message.pq_key := by
    simpa only [RegistrationSigning.signingMessageValues, stage, absBytes] using message pending request requested
  obtain ⟨next, resumed, _retained⟩ := pq_key pending stage
  rw [RegistrationBeaconInitExecutor.fromEd.eq_def] at supported
  simp only [RegistrationBeaconInitExecutor.continueWith, requested, simulateQ_bind, simulateQ_spec_query,
    signedReply, pure_bind, bytes] at supported
  rw [resumed] at supported
  exact hash_success identity next result supported

/-- The actual one-time source stage preserves identity selection and reaches successful outgoing publication. -/
theorem one_time_success (identity : PqxdhJointIdentity.IdentitySeed) (pending : registration.BeaconEd25519Signing)
    (stage : pending.stage = .OneTimeKey) (keys : Keys identity pending.state) (result : RustM (Result Pqxdh.Bytes))
    (supported : result ∈ support (simulateQ (callbacks (n := n) identity)
      (RegistrationBeaconInitExecutor.fromEd RegistrationNativeConcreteCodec.wire.encodeInit pending))) : Successful result := by
  obtain ⟨request, requested, _public, _role, _bytes⟩ := RegistrationSigning.ed_request_exact pending
  have signedReply := reply (n := n) identity pending keys request requested
  have bytes : TranscriptAuthParts.absSlice request.message = absBytes pending.state.started.message.one_time_key := by
    simpa only [RegistrationSigning.signingMessageValues, stage, absBytes] using message pending request requested
  obtain ⟨next, resumed, nextStage, retained⟩ := one_time pending stage
  rw [RegistrationBeaconInitExecutor.fromEd.eq_def] at supported
  simp only [RegistrationBeaconInitExecutor.continueWith, requested, simulateQ_bind, simulateQ_spec_query,
    signedReply, pure_bind, bytes] at supported
  rw [resumed] at supported
  have nextKeys : Keys identity next.state := by
    have same := congrArg (fun state : registration.BeaconInitState => state.beacon_identity) retained
    exact same.trans keys
  exact pq_success identity next nextStage nextKeys result supported

/-- The first actual signature stage passes through all three literal signing continuations and current packet encoding. -/
theorem prekey_success (identity : PqxdhJointIdentity.IdentitySeed) (pending : registration.BeaconEd25519Signing)
    (stage : pending.stage = .PreKey) (keys : Keys identity pending.state) (result : RustM (Result Pqxdh.Bytes))
    (supported : result ∈ support (simulateQ (callbacks (n := n) identity)
      (RegistrationBeaconInitExecutor.fromEd RegistrationNativeConcreteCodec.wire.encodeInit pending))) : Successful result := by
  obtain ⟨request, requested, _public, _role, _bytes⟩ := RegistrationSigning.ed_request_exact pending
  have signedReply := reply (n := n) identity pending keys request requested
  have bytes : TranscriptAuthParts.absSlice request.message = absBytes pending.state.started.message.prekey := by
    simpa only [RegistrationSigning.signingMessageValues, stage, absBytes] using message pending request requested
  obtain ⟨next, resumed, nextStage, retained⟩ := prekey pending stage
  rw [RegistrationBeaconInitExecutor.fromEd.eq_def] at supported
  simp only [RegistrationBeaconInitExecutor.continueWith, requested, simulateQ_bind, simulateQ_spec_query,
    signedReply, pure_bind, bytes] at supported
  rw [resumed] at supported
  have nextKeys : Keys identity next.state := by
    have same := congrArg (fun state : registration.BeaconInitState => state.beacon_identity) retained
    exact same.trans keys
  exact one_time_success identity next nextStage nextKeys result supported

/-- Literal source admission with the generated public identity passes its own pin gate and all outgoing stages. -/
theorem begin_success (identity : PqxdhJointIdentity.IdentitySeed) (pin : session.ServerAuthenticationPin)
    (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (identityKey : inputs.identity_public_key = PqxdhRootTableInitialization.rootArray (setup.joint.publicKeys identity).ed25519)
    (result : RustM (Result Pqxdh.Bytes))
    (supported : result ∈ support (simulateQ (callbacks (n := n) identity)
      (RegistrationBeaconInitExecutor.begin RegistrationNativeConcreteCodec.wire.encodeInit ⟨pin.binding⟩
        inputs coins pin))) : Successful result := by
  obtain ⟨started, _startedRun, begun⟩ := RegistrationSigningContinuations.begin_beacon_init_exact
    ⟨pin.binding⟩ inputs coins pin
  simp only [RegistrationBeaconInitExecutor.begin, begun, ne_self_iff_false, or_self, ite_false,
    RegistrationBeaconInitExecutor.continueWith] at supported
  apply prekey_success identity _ rfl _ result supported
  exact identityKey

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.reply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.pq_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.pq_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.one_time_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.one_time_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.prekey_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.prekey_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.begin_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityEd.begin_success

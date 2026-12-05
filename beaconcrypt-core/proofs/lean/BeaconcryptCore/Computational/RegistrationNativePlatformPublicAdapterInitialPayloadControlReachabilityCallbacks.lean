-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublished
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal

/-! Actual configured Create and Bundle callbacks supply their reached public replies and preserve the original one-use Server ownership. All probability and platform poststates are retained. This is local prefix support, not initialized positive eligibility. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks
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


variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "runtime" => RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.implementation
open RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership (image)

/-- Every actual configured Create result returns the generated owner and preserves the same Server ownership frame. -/
theorem create (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native) (previous : Unit) (result : (RustM (Option Nat) × Native) × Unit)
    (supported : result ∈ support (((runtime created owned (.inr (.create edPin mlPin keyId))).run before).run previous)) :
    ∃ owner, result.1.1 = .ok (some before.beacons.length) ∧
      result.1.2.beacons[before.beacons.length]? = some owner ∧ owner.phase = .fresh ∧
      owner.pin.binding = ⟨edPin, keyId⟩ ∧ owner.pin.public_key = mlPin ∧ image result.1.2 = image before := by
  change result ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
    (RegistrationNativeExperiment.beacon setup checks configuration.agreement.representation created
      (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId))).run before).run previous) at supported
  obtain ⟨owner, reply, present, phase, binding, publicKey⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth.platform_birth
      coins created edPin mlPin keyId before previous result supported
  exact ⟨owner, reply, present, phase, binding, publicKey,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.platform coins created _ before previous result supported⟩

/-- The actual source writer succeeds for the same fresh owner; the original pin, replay set and one-use session table survive the full dynamic publication. -/
theorem bundle (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (before : Native)
    (present : before.beacons[index]? = some owner) (fresh : owner.phase = .fresh)
    (previous : Unit) (result : (RustM (Option Pqxdh.Bytes) × Native) × Unit)
    (supported : result ∈ support (((runtime created owned (.inr (.bundle index))).run before).run previous)) :
    (∃ raw, result.1.1 = .ok (some raw)) ∧ image result.1.2 = image before := by
  change result ∈ support (((RegistrationNativePlatformExperiment.bundle coins setup checks configuration.agreement.representation
    created source (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) index).run before).run previous) at supported
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlBundleNormal.bundle] at supported
  have original := RegistrationNativePlatformHashReceipt.native_support coins _ _ previous result.2 supported
  exact ⟨RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBundle.native_success
    created index owner before present fresh result.1 original,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.platform coins created _ before previous result supported⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks.create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCallbacks.bundle

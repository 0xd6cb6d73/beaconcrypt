-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityEd
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativeMldsaSubstitution
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! The stronger live-disclosure control follows the actual typed incoming parser, the actual initial hash and all three Ed verification stages on its same published tuple. Its deliberately insecure verifier asserts no authentication security; these are exact source-support and parser-coupling laws without a whole-run success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming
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
variable {n : Nat}
attribute [local irreducible] registration.InitEd25519Verification.resume

def Successful (result : RustM (List Event × registration.InitAuthentication)) : Prop :=
  ∃ events accepted, result = .ok (events, .Accepted accepted)

/-- The current concrete ML verifier evaluates all exact typed operands and returns true. -/
theorem verify_ml (request : registration.MldsaVerificationRequest) :
    RegistrationAuthenticationShared.verifyMldsa source.verify request = true := rfl

/-- On every well-sized attached field the actual typed source verifier returns its complete literal suffix. -/
theorem verify_ed {size : Usize} (request : registration.Ed25519VerificationRequest)
    (value : Std.Array U8 size) (long : 64 ≤ request.signed.val.length)
    (suffix : request.signed.val.drop 64 = value.val) :
    RegistrationAuthenticationShared.verifyEd25519 (crypto hmac) request = .Some value.to_slice := by
  have keyLength : (absBytes request.public_key).length = 32 := by simp
  have signedLength : 64 ≤ (TranscriptAuthParts.absSlice request.signed).length := by simpa [TranscriptAuthParts.absSlice] using long
  have bytes : (TranscriptAuthParts.absSlice request.signed).drop 64 = absBytes value := by
    simpa only [TranscriptAuthParts.absSlice, absBytes, ← List.map_drop] using congrArg (List.map absByte) suffix
  unfold RegistrationAuthenticationShared.verifyEd25519
  change RegistrationAuthenticationShared.openedBytes
    (if (absBytes request.public_key).length = 32 then
      if 64 ≤ (TranscriptAuthParts.absSlice request.signed).length then
        some ((TranscriptAuthParts.absSlice request.signed).drop 64) else none
    else none) = _
  rw [ite_eq_left keyLength, ite_eq_left signedLength, bytes]
  exact RegistrationRawSealBridge.opened_roundtrip value.to_slice

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming.verify_ml' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming.verify_ml
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming.verify_ed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming.verify_ed

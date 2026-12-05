-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
/-! The additive KEM reply tag leaves complete free constructor and publication syntax unchanged. The original trusted interpreter is still separate: these free-prefix laws do not assume or assert whole initialized callback equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)

/-- The complete free constructor preserves the original sampler, metadata and owner-state source tree. -/
theorem create_program (edPin : PqxdhBeaconPhase2Preparation.Word32) (mlPin : Std.Array U8 1952#usize) (kid : U64) :
    RegistrationNativeBeaconFrontend.create (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) source edPin mlPin kid =
    RegistrationNativeBeaconFrontend.create
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source edPin mlPin kid := by
  rfl

/-- The complete free publication preserves original hashing/signing/writer syntax and all owner/environment states. -/
theorem bundle_program (owner : Nat) :
    RegistrationNativePlatformGenericBundle.program (n := n) (Auxiliary := RegistrationServerRoleBackend.State) Unit
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) source owner =
    RegistrationNativePlatformGenericBundle.program Unit
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source owner := by
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.create_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.create_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.bundle_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAdministrative.bundle_program

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource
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

local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
local notation "event" => RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent crypto codec
local notation "failure" => RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityFailure crypto codec

def bounds : PqxdhDeploymentInterface.FreshBounds := ⟨0, 0⟩

noncomputable def ordinary (bit : Bool) : StateT Unit ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile (n := 1)
    configuration ensureInit 0 0#u64 bounds bit client event

/-- The concrete source J event is exactly the public monitor J event at the ordinary frontend; no successful-run or source equality premise is added. -/
theorem source (bit : Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.profile bit = ordinary bit := by
  have common : RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.profile bit =
      RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.commonProfile (n := 1)
        configuration objects ensureInit serverEd 0 0#u64 () bit client event failure := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.profile
      RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.commonProfile
    apply congrArg (RegistrationNativePlatformPublicAdapterInitialPayloadSourceExecution.commonProfile (n := 1)
      configuration objects ensureInit serverEd 0 0#u64 () bit client)
    funext publication output
    exact (RegistrationNativePlatformPublicAdapterInitialPayloadEvents.observe_eligible crypto codec
      publication output.1 output.2.2.2).symm
  exact common.trans ((RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.common_source
    configuration objects ensureInit serverEd 0 0#u64 () bit client event failure).trans
      (RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.source_ordinary configuration objects ensureInit serverEd
        0 0#u64 () bounds bit client event failure))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.source

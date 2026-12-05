-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime
/-! A source runtime for the successful live-disclosure control forwards the literal actual typed callbacks, concrete serializers and dynamic reservation leaves. Its Boolean reservation answers agree with the separately checked configuration. It contains no initial-payload-only observation wrapper and makes no reachability or freshness assertion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration reservePeer reserveFrame reservePackets allocateJoin erased)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback

noncomputable def implementation {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp)) :=
  RegistrationNativePlatformOrdinaryExperiment.handler (setup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route (representation sharedTag hmac) created source owned
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation allocateJoin)
    reserveRegistration reservePeer reserveFrame erased
    (RegistrationNativePlatformConcreteSource.helper reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer reservePackets)

/-- These are exactly the independently configured actual source leaves, with no whole-handler correspondence premise. -/
theorem configured {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source) :
    letI : PublicWrapperPlatform.CryptoOperations := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal hmac
    implementation (n := n) sharedTag hmac created owned =
      RegistrationNativePlatformOrdinaryExperiment.handler (setup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).agreement.representation created source owned
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).keyView
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).allocateJoin)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).reserveRegistration
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).reservePeer
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).reserveFrame
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).erased
        (RegistrationNativePlatformConcreteSource.helper
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac).reservePackets) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.configured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.configured

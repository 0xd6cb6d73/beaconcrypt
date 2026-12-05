-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
/-! A source runtime for the successful live-disclosure control forwards the literal actual typed callbacks, concrete serializers and dynamic reservation leaves. Its Boolean reservation answers agree with the separately checked configuration. It contains no initial-payload-only observation wrapper and makes no reachability or freshness assertion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback

def reserveRegistration : StateT Unit ProbComp Bool := pure true
def reservePeer : StateT Unit ProbComp Bool := pure true
def reserveFrame (_ : Nat) : StateT Unit ProbComp (core.result.Result Unit Unit) := pure (.Ok ())
def reservePackets (_ : Usize) : StateT Unit ProbComp (core.result.Result Unit Unit) := pure (.Ok ())
def allocateJoin (_ : alloc.vec.Vec U8) (_ : Usize) : StateT Unit ProbComp (core.result.Result Unit Unit) := pure (.Ok ())
def erased : commitment.CommitmentTranscript := ⟨Std.Array.repeat 227#usize 0#u8⟩

noncomputable def implementation {n : Nat} (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp)) :=
  RegistrationNativePlatformOrdinaryExperiment.handler (setup hmac) checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route (representation hmac) created source owned
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation allocateJoin)
    reserveRegistration reservePeer reserveFrame erased
    (RegistrationNativePlatformConcreteSource.helper reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer reservePackets)

/-- These are exactly the independently configured actual source leaves, with no whole-handler correspondence premise. -/
theorem configured {n : Nat} (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source) :
    letI : PublicWrapperPlatform.CryptoOperations := RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.cryptography hmac
    letI : PublicWrapperPlatform.LocalOperations := RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalCrypto hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal hmac
    implementation (n := n) hmac created owned =
      RegistrationNativePlatformOrdinaryExperiment.handler (setup hmac) checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).agreement.representation created source owned
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).keyView
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).allocateJoin)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).reserveRegistration
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).reservePeer
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).reserveFrame
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).erased
        (RegistrationNativePlatformConcreteSource.helper
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration hmac).reservePackets) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.configured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.configured

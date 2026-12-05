-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource
/-! The configured source uses its existing individual capacity-allocation contract. No whole-source fee, callback law or additional allocator premise is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The existing individual capacity-only allocator contract lowers the actual configured source leaf, including its complete reply and platform computation. -/
theorem allocation_source (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val) :
    RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin =
      RegistrationNativePlatformConcreteSource.rawAllocation configuration.reserveFrame := by
  funext before capacity
  simp only [RegistrationNativePlatformExtractedSdkBuildNormal.allocation,
    RegistrationNativePlatformConcreteSource.rawAllocation, allocation]
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The configured literal baseOther derives its concrete fee using exactly the original primitive bounds and existing individual allocation contract. -/
theorem baseOther_draws
    (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (qSign : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (registrationBound : ∀ state, (configuration.reserveRegistration.run state).IsTotalQueryBound caps.registration)
    (peerBound : ∀ state, (configuration.reservePeer.run state).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount state, ((configuration.reserveFrame amount).run state).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount state, ((configuration.reservePackets amount).run state).IsTotalQueryBound caps.packet)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Domain)
    (before : RegistrationNativeKemServerState.State n source × P) :
    ((RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration created credential query).run before).IsTotalQueryBound
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost qSign caps query) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther,
    allocation_source configuration allocation]
  exact RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.ambient_draws
    setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.reservePackets
    configuration.erased qSign caps signing registrationBound peerBound bytesBound packetsBound query before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.allocation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.allocation_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.baseOther_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.baseOther_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.baseOther_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.ambient_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.allocation_source]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
  BeaconcryptCore.Computational.RegistrationNativePlatformExtractedSdkBuildNormal.allocation,
  BeaconcryptCore.Computational.RegistrationNativePlatformConcreteSource.helper,
  BeaconcryptCore.Computational.RegistrationNativePlatformConcreteSource.writer]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration.Configuration.allocateJoin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration.Configuration.reserveFrame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration.Configuration.reservePackets]

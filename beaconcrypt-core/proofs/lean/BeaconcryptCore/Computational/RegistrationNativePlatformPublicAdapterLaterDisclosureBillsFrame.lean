-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsStepEffect
import BeaconcryptCore.Computational.RegistrationNativeEntropyFrame
/-! The actual configured archival environment derives its complete Frame from the concrete callback sources. Only the original individual allocation equality and primitive/sampler bounds are used; no caller environment or whole-client certificate is assumed. Actual startup remains a separate World-client phase. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I}
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {R Error : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
include allocation in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem allocation_normal :
    RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin =
      RegistrationNativePlatformConcreteSource.rawAllocation configuration.reserveFrame := by
  funext before capacity
  simp only [RegistrationNativePlatformExtractedSdkBuildNormal.allocation,
    RegistrationNativePlatformConcreteSource.rawAllocation, allocation before capacity]
variable (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound qPacket)
    (originalSigning : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound qRegistration)
    (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound qPeer)
    (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound qBytes)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual configured archival environment has its complete Frame internally derived from original individual primitive/sampler contracts and the original allocation equality. Its separate native environment start is pure. -/
theorem configured_frame (hidden : Bool) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    RegistrationNativeEntropyFrame.Frame
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf configuration hidden initial selectedAccept selected prepared)
      0 (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes) := by
  constructor
  · change (pure none : ProbComp _).IsTotalQueryBound 0
    trivial
  · intro query before kind
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA]
    rw [allocation_normal configuration allocation]
    exact step_effect (n := n) (setup := setup) (checks := checks)
      (representation := configuration.agreement.representation) (credential := initial.credential)
      (view := configuration.keyView) (failure := configuration.sealFailure)
      (reserveRegistration := configuration.reserveRegistration) (reservePeer := configuration.reservePeer)
      (reserveBytes := configuration.reserveFrame) (reservePackets := configuration.reservePackets)
      (erased := configuration.erased) (qKeygen := qKeygen) (qPacket := qPacket)
      (qRegistration := qRegistration) (qEncap := qEncap) (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes)
      (keygenBound := keygenBound) (packetsBound := packetsBound) (originalSigning := originalSigning)
      (encapBound := encapBound) (registrationBound := registrationBound) (peerBound := peerBound)
      (bytesBound := bytesBound) (functional := functional) hidden selectedAccept selected prepared kind query before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.configured_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.configured_frame

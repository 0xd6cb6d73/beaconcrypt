-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedNativeEffectBounds
/-! The complete actual first gated archival program derives its World effect budget from the internally checked configured environment Frame and the original per-capacity public frame reservation sampler. Original public adversary boundedness is compiled internally. -/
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
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- The actual archival frame reservation preserves its original individual sampler bound and every platform reply/poststate. -/
theorem reserve_a_draws (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (qBytes : Nat)
    (bounded : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound qBytes)
    (amount : Nat) (before : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserve amount).run before).IsTotalQueryBound qBytes := by
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA_run,
    IsTotalQueryBound, isQueryBound_map_iff] using bounded amount before.entry.platform
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {R Error : Type}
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
variable {Value : Type}
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact first gated archival World program has its effect budget derived from original public boundedness and original narrow primitive/sampler contracts; its Frame and frame-reservation certificate are constructed internally. -/
theorem program_effect (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects .P budget work)
    (hidden : Bool) (initial : RegistrationNativeExperiment.Initial n KemSK source) (previous : P)
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (kind : PqxdhRecordLiftInterface.EffectKind) :
    (RegistrationNativePlatformGatedNativeEntropy.program
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf configuration hidden initial selectedAccept selected prepared)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
      setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds .P (RegistrationNativePlatformPublicAdapterInterface.compile .P work)
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial)).IsQueryBoundP
      (PqxdhRecordLiftBudget.WorldEffect kind)
      (RegistrationNativePlatformGatedNativeEffectBounds.effectBudget budget bounds
        (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes) qBytes kind) := by
  exact RegistrationNativePlatformGatedNativeEffectBounds.program _ 0
    (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes)
    (configured_frame (configuration := configuration) (allocation := allocation)
      (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
      (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
      (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
      (functional := functional) hidden initial selectedAccept selected prepared)
    _ qBytes (reserve_a_draws configuration.reserveFrame qBytes bytesBound)
    setup.source.crypto _ initial.public.serverKeyId bounds .P budget _
    (RegistrationNativePlatformPublicAdapterInterface.compile_bound .P budget work bounded)
    initial.created _ kind
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.reserve_a_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.reserve_a_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.program_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.program_effect

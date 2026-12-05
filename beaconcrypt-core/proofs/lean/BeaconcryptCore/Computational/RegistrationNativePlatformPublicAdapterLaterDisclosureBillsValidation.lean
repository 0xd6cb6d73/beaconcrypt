-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsWorkBill
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPlaintext
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds
/-! Every exact selected full-output validation adversary of the actual initialized archival World client has source coins, hashes, one seal, raw and submitted-byte bills. The actual scheduled bill and actual source plaintext proof discharge all inputs internally, retaining both challenger sampling costs. -/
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
open PqxdhDeploymentInterface (Budget FreshBounds)
variable {n : Nat}
variable {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable {Out : Type}
variable (bounds : FreshBounds) (budget : Budget)
    (first : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (previous : P) (identityIndex : Nat) (serverKeyId : U64) (qGenerate : Nat)
    (generation : source.generate.IsTotalQueryBound qGenerate) (postCaps : Fin 3 → Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (first publication))
    (postBounded : ∀ publication value reveal,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (second publication value reveal))
variable {Reader Response : Type}
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (observe : RegistrationNativeRecordPackage.View n
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA n source KemSK P) (Value × Out) → Bool)
    (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
    (step : Fin (PqxdhRecordLiftIdeal.hops n budget))
local notation "world" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n)
  configuration bounds first second budget previous (pure true) identityIndex serverKeyId target
local notation "fullBill" => bill budget bounds qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes postCaps target
local notation "selectedClient" => PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
  (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route (RegistrationNativeRecordPackage.client world)
    (RegistrationNativeRecordViewCrypto.decision observe) budget step)
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional generation bounded postBounded in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual selected full-output validation reduction and its real/random challengers have their complete resource certificate, from original admissible inputs and literal public/fresh byte admission. -/
theorem validation_resources :
    AdaptiveCtxFullOutputResourceBounds.ValidationResources (RawCtxUniversalDecoder.decoder codec.frameRead)
      setup.source.crypto selectedClient (fullBill .uniform + 64 * fullBill .hash)
      (fullBill .hash) 1 (fullBill .raw) (RegistrationNativePlaintextPredicates.payloadCap bounds) := by
  have programBilled := fun kind => billed (n := n) (configuration := configuration) (allocation := allocation)
    (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
    (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
    (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
    (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
    (functional := functional) (bounds := bounds) (budget := budget) (first := first) (second := second)
    (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
    (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps)
    (bounded := bounded) (postBounded := postBounded) target codec.frameRead route PqxdhRecordLiftProtocol.initialControl kind
  have stepBills := PqxdhRecordLiftLaterCtx.step_bills_of setup codec route (RegistrationNativeRecordPackage.client world)
    fullBill programBilled (RegistrationNativeRecordViewCrypto.decision observe) 0
    (RegistrationNativeRecordViewCrypto.decision_coins observe) budget step
  obtain ⟨qUniform, qPrivate, allowed, uniformBound, privateBound⟩ := stepBills.1
  have actual := PqxdhRecordLiftCtxModeBounds.decision_budgets setup.source.crypto
    (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route (RegistrationNativeRecordPackage.client world)
      (RegistrationNativeRecordViewCrypto.decision observe) budget step)
    qUniform qPrivate (fullBill .hash) 1 (fullBill .raw)
    uniformBound privateBound stepBills.2.1 stepBills.2.2.1 stepBills.2.2.2
  have sourceUniform : (selectedClient).IsQueryBoundP AdaptiveCtxQueryBounds.SourceUniform
      (fullBill .uniform + 64 * fullBill .hash) := actual.1.mono (by simpa only [Nat.add_zero] using allowed)
  exact AdaptiveCtxFullOutputResourceBounds.validation_resources (RawCtxUniversalDecoder.decoder codec.frameRead)
    setup.source.crypto selectedClient (fullBill .uniform + 64 * fullBill .hash) (fullBill .hash) 1 (fullBill .raw)
    (RegistrationNativePlaintextPredicates.payloadCap bounds) sourceUniform actual.2.1 actual.2.2.1 actual.2.2.2
    (selected_plaintext_bound (configuration := configuration) (bounds := bounds) (first := first) (second := second)
      (budget := budget) (previous := previous) (ensureInit := pure true) (identityIndex := identityIndex)
      (serverKeyId := serverKeyId) codec route observe target step)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.validation_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.validation_resources

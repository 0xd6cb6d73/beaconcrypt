-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixCapabilities
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsValidation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsResourceLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame
/-! The actual archival World client has the complete named resource conjunction required by the later-disclosure endpoint: encoded record/category/hash/validation bills, the actual adaptive post service, both source KEM capability certificates, native and KEM-preparing prefix reduction bills, and the actual A+F entry-query count. All source and prefix counts are derived internally from the original individual resource inputs and public/post budgets. -/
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
open RegistrationNativePlatformPublicExternalCaps (Caps)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value Out Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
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
variable (caps : Caps) (qKeygen qEncap qSign qGenerate : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (generation : source.generate.IsTotalQueryBound qGenerate)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
    (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (bounds : FreshBounds) (budget : Budget)
    (first : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (previous : P) (identityIndex : Nat) (serverKeyId : U64) (postCaps : Fin 3 → Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (first publication))
    (postBounded : ∀ publication value reveal,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (second publication value reveal))
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (observe : RegistrationNativeRecordPackage.View n
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA n source KemSK P) (Value × Out) → Bool)
    (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool)
    (target : Target budget)
local notation "world" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n)
  configuration bounds first second budget previous (pure true) identityIndex serverKeyId target
local notation "fullBill" => bill budget bounds qGenerate qKeygen caps.packet caps.registration qEncap caps.peer qSign caps.bytes postCaps target
local notation "after" => RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second decision
local notation "selectedClient" => fun step => PqxdhRecordLiftCtxModes.decisionClient setup.source.crypto
  (PqxdhRecordLiftLaterCtx.stepClientOf setup codec route (RegistrationNativeRecordPackage.client world)
    (RegistrationNativeRecordViewCrypto.decision observe) budget step)
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete named resource certificate for the actual client and concrete pure prefix/record observers. Its nine conjuncts expose every original record, post, prefix and entry resource obligation. -/
def Resources : Prop :=
  PqxdhRecordLiftLaterWorlds.RecordBounded budget (RegistrationNativeRecordPackage.client world) ∧
  (∀ kind, PqxdhRecordLiftCtxProgramBounds.Weighted (PqxdhRecordLiftCtxProtocolBounds.categoryCost kind)
    (PqxdhRecordLiftProtocol.schedule codec.frameRead route (RegistrationNativeRecordPackage.client world)
      PqxdhRecordLiftProtocol.initialControl) (fullBill kind)) ∧
  fullBill .hash = firstHash budget + postCaps 2 ∧
  (∀ step : Fin (PqxdhRecordLiftIdeal.hops n budget),
    AdaptiveCtxFullOutputResourceBounds.ValidationResources (RawCtxUniversalDecoder.decoder codec.frameRead)
      setup.source.crypto (selectedClient step) (fullBill .uniform + 64 * fullBill .hash)
      (fullBill .hash) 1 (fullBill .raw) (RegistrationNativePlaintextPredicates.payloadCap bounds)) ∧
  (∀ (initial : RegistrationNativeExperiment.Initial n KemSK source) result reveal
      (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P),
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.Resources setup checks configuration.agreement.representation
      initial.created postCaps (after initial.public result reveal) before) ∧
  (∀ initial : RegistrationNativeExperiment.Initial n KemSK source,
    PrefixKemResources (E := E) setup checks bounds .P first after budget initial [] target.1.val) ∧
  (∀ (initial : RegistrationNativeExperiment.Initial n KemSK source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
    PrefixFamilyResources setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
        target.2.val prepared.pairs prepared.publicKey prepared.challenge target.1.val
        (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
          (RegistrationNativeKemServerState.project initial.state, previous))) initial.created []
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds .P first initial)
        (after initial.public))
      (PrefixNativeCoins qSign caps qKeygen qEncap bounds budget postCaps) (PrefixLowCount bounds budget)) ∧
  (∀ initial : RegistrationNativeExperiment.Initial n KemSK source,
    PrefixFamilyResources setup.hmac
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
        bounds .P first after budget previous [] initial target.1 target.2)
      (PrefixExtractCoins qSign caps qKeygen qEncap bounds budget postCaps) (PrefixLowCount bounds budget)) ∧
  (∀ initial : RegistrationNativeExperiment.Initial n KemSK source,
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds .P first after budget previous
      initial target.1 target.2).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := PqxdhServerAuthKeySchedule.Output))
      (budget.accept + budget.finish))
include allocation keygenBound encapBound generation signing registrationBound peerBound bytesBound packetsBound functional bounded postBounded in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual archival resource certificate is derived from the original allocation, individual source/platform sampler contracts and public/post budgets. No caller client bill, Frame, whole execution relation or desired-security premise remains. -/
theorem resources : Resources (n := n) (configuration := configuration) (caps := caps) (qKeygen := qKeygen) (qEncap := qEncap) (qSign := qSign)
    (qGenerate := qGenerate) (bounds := bounds) (budget := budget) (first := first) (second := second)
    (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId) (postCaps := postCaps)
    (codec := codec) (route := route) (observe := observe) (decision := decision) (target := target) := by
  have afterBounded : ∀ publication result reveal,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (after publication result reveal) := by
    intro publication result reveal kind
    simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after, bind_pure_comp,
      isQueryBoundP_map_iff] using postBounded publication (Prod.fst <$> result) reveal kind
  refine ⟨records (configuration := configuration) (bounds := bounds) (first := first) (second := second)
    (budget := budget) (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
    (bounded := bounded) target, ?_, hash_bill budget bounds qGenerate qKeygen caps.packet caps.registration qEncap
      caps.peer qSign caps.bytes postCaps target, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kind
    exact billed (n := n) (configuration := configuration) (allocation := allocation)
      (qKeygen := qKeygen) (qPacket := caps.packet) (qRegistration := caps.registration) (qEncap := qEncap)
      (qPeer := caps.peer) (qSign := qSign) (qBytes := caps.bytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := signing) (encapBound := encapBound)
      (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
      (functional := functional) (bounds := bounds) (budget := budget) (first := first) (second := second)
      (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
      (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps)
      (bounded := bounded) (postBounded := postBounded) target codec.frameRead route PqxdhRecordLiftProtocol.initialControl kind
  · intro step
    exact validation_resources (n := n) (configuration := configuration) (allocation := allocation)
      (qKeygen := qKeygen) (qPacket := caps.packet) (qRegistration := caps.registration) (qEncap := qEncap)
      (qPeer := caps.peer) (qSign := qSign) (qBytes := caps.bytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := signing) (encapBound := encapBound)
      (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
      (functional := functional) (bounds := bounds) (budget := budget) (first := first) (second := second)
      (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
      (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps)
      (bounded := bounded) (postBounded := postBounded) codec route observe target step
  · intro initial result reveal before
    simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after, bind_pure_comp] using
      post_resources (configuration := configuration) second postCaps postBounded initial (Prod.fst <$> result) reveal
        (decision initial.public result) before
  · intro initial
    exact prefix_kem_resources setup checks bounds .P first after budget bounded initial [] target.1.val
  · intro initial prepared
    exact prefix_family_resources configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
      keygenBound encapBound functional bounds .P first after budget bounded postCaps afterBounded initial previous [] target.2.val
      prepared.pairs prepared.publicKey prepared.challenge target.1.val
  · intro initial
    exact prefix_extract_resources configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
      keygenBound encapBound functional bounds .P first after budget bounded postCaps afterBounded initial previous [] target.1 target.2
  · intro initial
    exact entry_count (configuration := configuration) bounds budget first after previous bounded initial target.1 target.2
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Resources
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.resources

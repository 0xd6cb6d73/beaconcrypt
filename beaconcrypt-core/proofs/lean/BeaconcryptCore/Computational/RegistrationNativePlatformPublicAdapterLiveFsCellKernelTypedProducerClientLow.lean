-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))



local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "WordState" => (ModelState × Receipt)



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)



local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential selected pairs publicKey challenge candidate

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal Get installs and returns the exact source mask while leaving both private histories unchanged. -/
theorem get_source (selectedAccept : Nat) (before : WordState × List Entry) :
    (selectedService selectedAccept (.inl (.inr (.inl ())))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1.1.1,
        (((((RegistrationNativeKemServerState.mask before.1.1.1.1.1, before.1.1.1.1.2), before.1.1.1.2), before.1.1.2), before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation, StateT.run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed, RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther]
  have get := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get
    setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) true before.1.1
  simp only [StateT.run] at get
  rw [get]
  simp [RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions]


open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (PhaseWindow)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual lowered client obtains its own Get mask, then gives every new producer its same-call source Window and selected exposure. -/
theorem client_low_good (selectedAccept : Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n)
      configuration created credential selected pairs publicKey challenge candidate selectedAccept before.2)
    (window : PhaseWindow selectedAccept before.1.1)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow scope low).run clientBefore)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n)
      configuration created credential selected pairs publicKey challenge candidate selectedAccept result.2.2 := by
  change result ∈ support ((simulateQ (selectedService selectedAccept) (do
    let opening ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
    let outcome ← liftM ((RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).query
      (.inl (.inl (opening.parsedAccepts, low))))
    pure ((outcome.1, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow scope low outcome.1 outcome.2 opening clientBefore) :
      RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK))).run before) at called
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure] at called
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient, simulateQ_spec_query] at called
  rw [get_source configuration created credential selected pairs publicKey challenge candidate selectedAccept before] at called
  simp only [pure_bind, mem_support_bind_iff] at called
  obtain ⟨middle, first, rest⟩ := called
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed, StateT.run] at first
  simp only [mem_support_pure_iff] at rest
  cases rest
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ first
  have initialWindow : PhaseWindow selectedAccept
      (((RegistrationNativeKemServerState.mask before.1.1.1.1.1, before.1.1.1.1.2), before.1.1.1.2), before.1.1.2) := by
    simpa [PhaseWindow, RegistrationNativeKemServerState.mask] using window
  let masked : ModelState := (((RegistrationNativeKemServerState.mask before.1.1.1.1.1, before.1.1.1.1.2), before.1.1.1.2), before.1.1.2)
  let start : ((ModelState × Receipt) × Obs) × List Entry := (((masked, before.1.2), []), before.2)
  have good := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.low_good configuration created credential
    selected pairs publicKey challenge candidate _ selectedAccept low start actual prior initialWindow rfl reached
  simpa only [same] using good

#guard_full_output_values get_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get]
#guard_full_output_values client_low_good includes [get_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.low_good]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.client_low_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.client_low_good

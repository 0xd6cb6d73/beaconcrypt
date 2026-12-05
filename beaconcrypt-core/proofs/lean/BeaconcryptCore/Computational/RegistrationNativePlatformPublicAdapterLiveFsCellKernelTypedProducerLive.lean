-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordLedgerWindow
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLive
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



open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (PhaseWindow)
local notation "Cache" => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "Template" => RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal stopped live template jointly retains producer positions and the actual selected getter window. -/
theorem live_window {Value : Type}
    (selectedAccept : Nat) (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
    (native : Native (n := n) (source := source) (P := P)) (pool : RegistrationNativeSecretWordKemPool.Pool KemSK) (cache : Cache)
    (result : Bool × (WordState × List Entry))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential
      selected pairs publicKey challenge candidate selectedAccept)
      (Template setup.source budget filter guess target winning created credential publication bounds adversary)).run
        (((((native, ((pool, none), [])), cache), ⟨none, none, []⟩)), []))) :
    result.2.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = result.2.1.2.retained ∧
      PhaseWindow selectedAccept result.2.1.1 := by
  constructor
  · apply RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_aligned
      configuration created credential selected pairs publicKey challenge candidate selectedAccept _ _ result ?_ called
    rfl
  · have erased : (result.1, result.2.1.1) ∈ support ((simulateQ (fun query => simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query))
      (Template setup.source budget filter guess target winning created credential publication bounds adversary)).run
        ((native, ((pool, none), [])), cache)) := by
      rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase
        configuration created credential selected pairs publicKey challenge candidate selectedAccept
        (Template setup.source budget filter guess target winning created credential publication bounds adversary)
        (((((native, ((pool, none), [])), cache), ⟨none, none, []⟩)), []), support_map, Set.mem_image]
      exact ⟨result, called, rfl⟩
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.live_template_window
      setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
      configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) selectedAccept
      budget filter guess target winning publication bounds adversary native pool cache (result.1, result.2.1.1) erased

#guard_full_output_values live_window includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_aligned, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.live_template_window, RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLive.live_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLive.live_window

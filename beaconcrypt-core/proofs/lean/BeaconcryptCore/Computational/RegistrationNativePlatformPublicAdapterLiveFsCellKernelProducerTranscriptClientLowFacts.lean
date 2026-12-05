-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts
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
/-- The actual client Low callback derives its parser increment and fresh allocation position from its literal opening Get. -/
theorem query_facts (selectedAccept : Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow scope low).run clientBefore)).run before)) :
    result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts + RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_increment low ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length +
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.allocation low result.1.1).isSome.toNat ∧
      ∀ handle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.allocation low result.1.1 = some handle →
        handle = before.1.1.1.1.1.server.sessions.length := by
  let opening := RegistrationNativeKemServerState.mask before.1.1.1.1.1
  let masked : ModelState := (((opening, before.1.1.1.1.2), before.1.1.1.2), before.1.1.2)
  let start : WordState × List Entry := ((masked, before.1.2), before.2)
  have getCalled : (opening, start) ∈ support ((selectedService selectedAccept (.inl (.inr (.inl ())))).run before) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source configuration created credential
      selected pairs publicKey challenge candidate selectedAccept before]
    simp [opening, start, masked]
  have getInv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.query_invariant configuration created credential
    selected pairs publicKey challenge candidate selectedAccept (.inl (.inr (.inl ()))) before (opening, start) prior getCalled
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowSource.query_source
    configuration created credential selected pairs publicKey challenge candidate selectedAccept scope low clientBefore before] at called
  obtain ⟨actual, reached, rfl⟩ := mem_support_map_peel _ _ called
  have count := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter.low_counter
    configuration created credential selected pairs publicKey challenge candidate (decide (opening.parsedAccepts = selectedAccept))
    low ((start.1, []), start.2) actual.2 actual.1 reached
  have length := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.low_length
    configuration created credential selected pairs publicKey challenge candidate (decide (opening.parsedAccepts = selectedAccept))
    low ((start.1, []), start.2) actual.2 actual.1 getInv.1 reached
  exact ⟨count, length.1, length.2⟩

#guard_full_output_values query_facts includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowSource.query_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.query_invariant, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter.low_counter, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowLength.low_length]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts.query_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientLowFacts.query_facts

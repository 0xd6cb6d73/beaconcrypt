-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordLowCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow
/-! Actual producer allocation and parser-counter stamping refer to the same supported Accept and its complete source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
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
local notation "observed" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The monitored public Low callback retains exactly the actual concrete parser's increment, on every outcome. -/
theorem low_counter (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low)
    (called : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run before)) :
    after.1.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.1.parsedAccepts +
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_increment low := by
  have retained : ((reply, after.1.2), after.1.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low)).run before.1.2)).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_erase
      configuration created credential selected pairs publicKey challenge candidate exposed low before.1.1 before.1.2 before.2,
      support_map, Set.mem_image]
    exact ⟨(reply, after), called, rfl⟩
  have native : ((reply, after.1.2), after.1.1.1) ∈ support ((simulateQ modelService
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low)).run before.1.2)).run before.1.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase modelService
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low)).run before.1.2)
      before.1.1, support_map, Set.mem_image]
    exact ⟨((reply, after.1.2), after.1.1), retained, rfl⟩
  unfold RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther at native
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_low_counter
    setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
    low before.1.2 before.1.1.1 ((reply, after.1.2), after.1.1.1) native

#guard_full_output_values low_counter includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_erase, RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_low_counter]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter.low_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter.low_counter

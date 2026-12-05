-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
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

/-- Execute the literal typed Word callback while collecting its real Fixed-root replies. -/
noncomputable def observedTyped (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    StateT (WordState × Obs) ProbComp (RegistrationNativeRawAdapter.TypedSpec.Range query) := fun before =>
  (fun result => (result.1.1, (result.2, result.1.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)).run before.2)).run before.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Dropping the accumulated private observation recovers the actual unobserved typed callback exactly. -/
theorem observed_erase (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : WordState × Obs) :
    Prod.map id Prod.fst <$> (observedTyped configuration created credential selected pairs publicKey challenge candidate exposed query).run before =
      (actualTyped query).run before.1 := by
  simp only [observedTyped, StateT.run, Functor.map_map, Prod.map_def, id_eq]
  have equality := congrArg (fun work => (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService) work).run before.1)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query) before.2)
  simp only [simulateQ_map, StateT.run_map] at equality
  convert equality using 1
  all_goals rfl


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The real Fixed-root observations and the position-aligned producer sidecar coexist in the same adaptive typed execution. -/
theorem program_aligned {Value : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : (WordState × Obs) × List Entry) (result : Value × ((WordState × Obs) × List Entry))
    (aligned : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned (fun state : WordState × Obs => state.1.2) before)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : WordState × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : WordState × Obs => state.1.2)
        (observedTyped configuration created credential selected pairs publicKey challenge candidate exposed)) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned (fun state : WordState × Obs => state.1.2) result.2 := by
  apply RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.program_aligned _ _ _ work before result aligned ?_ called
  intro query state after reached
  have erased : (after.1, after.2.1) ∈ support ((actualTyped query).run state.1) := by
    rw [← observed_erase configuration created credential selected pairs publicKey challenge candidate exposed query state, support_map, Set.mem_image]
    exact ⟨after, reached, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix modelService
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)
    state.1 (after.1, after.2.1) erased

#guard_full_output_values observed_erase includes [RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase]
#guard_full_output_values program_aligned includes [observed_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.program_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.program_aligned

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory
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



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual indexed callback preserves the entire earlier producer-record prefix. -/
theorem query_suffix (query : (Indexed).Domain) (before : WordState × List Entry)
    (result : (Indexed).Range query × (WordState × List Entry))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service configuration created credential selected pairs publicKey challenge candidate exposed query).run before)) :
    ∃ suffix, result.2.2 = before.2 ++ suffix := by
  cases query with
  | inl q => cases q with
    | inl q =>
      rcases q with ⟨ordinal, low⟩
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service, StateT.run] at called
      obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
      subst result
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory.program_suffix
        (fun state : WordState × Obs => state.1.1.1.1.1.parsedAccepts) (fun state : WordState × Obs => state.1.2) typedSource
        (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire) (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))
        ((before.1, []), before.2) actual reached
    | inr q =>
      refine ⟨[], ?_⟩
      simpa using RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.nonlow_same
        configuration created credential selected pairs publicKey challenge candidate exposed q before result called
  | inr q =>
    refine ⟨[], ?_⟩
    simpa using RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.reveal_same
      configuration created credential selected pairs publicKey challenge candidate exposed q before result called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Later arbitrary adaptive indexed calls preserve every producer stamp at its original list position. -/
theorem program_suffix {Value : Type} (work : OracleComp Indexed Value) (before : WordState × List Entry)
    (result : Value × (WordState × List Entry))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service configuration created credential selected pairs publicKey challenge candidate exposed) work).run before)) :
    ∃ suffix, result.2.2 = before.2 ++ suffix := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service configuration created credential selected pairs publicKey challenge candidate exposed)
    (fun state => ∃ suffix, state.2 = before.2 ++ suffix) ?_ work before ⟨[], by simp⟩ result called
  intro query current prior reached call
  obtain ⟨earlier, old⟩ := prior
  obtain ⟨later, new⟩ := query_suffix configuration created credential selected pairs publicKey challenge candidate exposed query current reached call
  refine ⟨earlier ++ later, ?_⟩
  rw [new, old, List.append_assoc]

#guard_full_output_values query_suffix includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory.program_suffix, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.nonlow_same, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.reveal_same]
#guard_full_output_values program_suffix includes [query_suffix]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory.query_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory.query_suffix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory.program_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory.program_suffix

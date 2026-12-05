-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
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


/-- Use the real selected-Accept exposure rule at each indexed callback. -/
noncomputable def service (selectedAccept : Nat) : QueryImpl Indexed (StateT (WordState × List Entry) ProbComp) :=
  fun query => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service configuration created credential
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query) query

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The selected service erases to the original selected indexed source, including adaptive exposure and all failure outcomes. -/
theorem program_erase {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value) (before : WordState × List Entry) :
    Prod.map id Prod.fst <$> (simulateQ (service configuration created credential selected pairs publicKey challenge candidate selectedAccept) work).run before =
      (simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query)))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) work).run before.1 := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst _ work before
  intro query current
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase configuration created credential
    selected pairs publicKey challenge candidate _ query current

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual selected adaptive indexed source preserves receipt-position alignment. -/
theorem program_aligned {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value)
    (before : WordState × List Entry) (result : Value × (WordState × List Entry))
    (prior : before.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = before.1.2.retained)
    (called : result ∈ support ((simulateQ (service configuration created credential selected pairs publicKey challenge candidate selectedAccept) work).run before)) :
    result.2.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = result.2.1.2.retained := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query (service configuration created credential selected pairs publicKey challenge candidate selectedAccept)
    (fun state => state.2.map RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry.binding = state.1.2.retained)
    ?_ work before prior result called
  intro query current old reached call
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_aligned configuration created credential
    selected pairs publicKey challenge candidate _ query current reached old call

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Later selected callbacks never reorder or remove an earlier exact producer stamp. -/
theorem program_suffix {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value)
    (before : WordState × List Entry) (result : Value × (WordState × List Entry))
    (called : result ∈ support ((simulateQ (service configuration created credential selected pairs publicKey challenge candidate selectedAccept) work).run before)) :
    ∃ suffix, result.2.2 = before.2 ++ suffix := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query (service configuration created credential selected pairs publicKey challenge candidate selectedAccept)
    (fun state => ∃ suffix, state.2 = before.2 ++ suffix) ?_ work before ⟨[], by simp⟩ result called
  intro query current prior reached call
  obtain ⟨earlier, old⟩ := prior
  obtain ⟨later, new⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory.query_suffix
    configuration created credential selected pairs publicKey challenge candidate _ query current reached call
  refine ⟨earlier ++ later, ?_⟩
  rw [new, old, List.append_assoc]


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Erasing both private producer stamps and private receipts recovers the literal selected root-model execution. -/
theorem native_erase {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value) (before : WordState × List Entry) :
    Prod.map id (fun state => state.1.1) <$>
      (simulateQ (service configuration created credential selected pairs publicKey challenge candidate selectedAccept) work).run before =
      (simulateQ (fun query => simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) work).run before.1.1 := by
  have second : Prod.map id Prod.fst <$>
      (simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query)))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) work).run before.1 =
      (simulateQ (fun query => simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) work).run before.1.1 := by
    apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst _ work before.1
    intro query current
    exact RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase _ _ current
  have first := program_erase configuration created credential selected pairs publicKey challenge candidate selectedAccept work before
  have combined := congrArg (Functor.map (Prod.map id Prod.fst)) first
  simp only [Functor.map_map, Prod.map_def, id_eq] at combined second
  exact combined.trans second

#guard_full_output_values program_erase includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase]
#guard_full_output_values program_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_aligned]
#guard_full_output_values program_suffix includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexedHistory.query_suffix]
#guard_full_output_values native_erase includes [program_erase, RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_aligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.program_suffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase

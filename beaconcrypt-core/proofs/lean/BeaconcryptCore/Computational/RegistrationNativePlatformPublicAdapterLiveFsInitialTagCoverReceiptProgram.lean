-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptRead
/-! The original adaptive initial program retains its SAME designation receipts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
private theorem nested_relation {ιA ιB Value σ τ : Type} {A : OracleSpec ιA} {B : OracleSpec ιB}
    (outer : QueryImpl A (StateT σ (OracleComp B))) (inner : QueryImpl B (StateT τ ProbComp))
    (predicate : σ → τ → Prop)
    (steps : ∀ query client before result, predicate client before →
      result ∈ support ((simulateQ inner ((outer query).run client)).run before) → predicate result.1.2 result.2)
    (work : OracleComp A Value) (client : σ) (before : τ) (prior : predicate client before)
    (result : (Value × σ) × τ)
    (called : result ∈ support ((simulateQ inner ((simulateQ outer work).run client)).run before)) :
    predicate result.1.2 result.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack outer inner)
    (fun state => predicate state.1 state.2)
    (by
      intro query state invariant reached called
      rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply] at called
      obtain ⟨actual, supported, rfl⟩ := mem_support_map_peel _ _ called
      exact steps query state.1 state.2 actual invariant supported)
    work (client, before) prior point supported

variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "Model" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "LibState" => (Model × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) ×
  List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "S" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service (n := n)
  configuration created credential selected pairs publicKey challenge candidate
local notation "Lower" => RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK
local notation "History" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History
local notation "wire" => RegistrationNativeConcreteCodec.wire
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service

local notation "Client" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK
local notation "Prefix" => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix

/-- Every actual initial query preserves designation History at its SAME complete callback result. -/
theorem initial_query_history (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (client : Client) (before : LibState)
    (result : ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query × Client) × LibState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History wire (Prefix client.transcript) before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit query).run client)).run before)) :
    History wire (Prefix result.1.2.transcript) result.2.2
      result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  cases query with
  | inl issued =>
    cases issued with
    | inl ordinary =>
      exact initial_ordinary_history configuration created credential selected pairs publicKey challenge candidate
        selectedAccept ordinary client before result prior history called
    | inr challengeQuery =>
      cases challengeQuery with
      | build session left right =>
        exact initial_challenge_history configuration created credential selected pairs publicKey challenge candidate
          selectedAccept bit session left right client before result prior history called
  | inr request =>
    exact initial_read_history configuration created credential selected pairs publicKey challenge candidate
      selectedAccept policy refused request client before result history called

/-- The original adaptive program preserves full producer invariants and its actual initial designation History together. -/
theorem initial_program_history (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (client : Client) (before : LibState) (result : (Value × Client) × LibState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History wire (Prefix client.transcript) before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run client)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) result.2 ∧
      History wire (Prefix result.1.2.transcript) result.2.2
        result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  exact nested_relation
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit)
    (S selectedAccept)
    (fun client state => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) state ∧
      History wire (Prefix client.transcript) state.2 state.1.1.1.1.1.parsedAccepts state.1.1.1.1.1.server.sessions.length)
    (by
      intro query current before point invariant supported
      exact ⟨producer_program_invariant configuration created credential selected pairs publicKey challenge candidate
        selectedAccept ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit query).run current)
        before point invariant.1 supported,
        initial_query_history configuration created credential selected pairs publicKey challenge candidate
          selectedAccept policy refused bit query current before point invariant.1 invariant.2 supported⟩)
    work client before ⟨prior, history⟩ result called

/-- SAME physical startup/OWN Ready internally initializes History for the entire original adaptive initial program. -/
theorem physical_initial_program_history [AdapterServerConstructorPrimitive.Standard]
    (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
      (AdapterServerConstructorStartup.edCore ensureInit))
    (ml : AdapterServerConstructorGeneration.MldsaContract configuration.generator configuration.view (RegistrationNativeMldsa.generate source))
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready)
    (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (result : (Value × Client) × LibState)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
        configuration ready.initial.created ready.initial.credential selected pairs publicKey challenge candidate selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler
        ready.initial.created ready.initial.credential policy refused bit) work).run
          RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial)).run
      (coldProduct (KemSK := KemSK) ((RegistrationNativeKemServerState.project ready.initial.state, previous),
        (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots).1)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) result.2 ∧
      History wire (Prefix result.1.2.transcript) result.2.2
        result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  have shape := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold
    (setup := setup) (generator := configuration.generator) (view := configuration.view) (views := configuration.views)
    (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
    previous identityIndex identifier rng packet ready returned
  have initialized := physical_product_cold
    (setup := setup) (generator := configuration.generator) (view := configuration.view) (views := configuration.views)
    (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd) (ml := ml)
    previous identityIndex identifier rng packet ready returned roots
  have history : History wire
      (Prefix (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial (n := n) (source := source) (KemSK := KemSK)).transcript)
      (coldProduct (KemSK := KemSK) ((RegistrationNativeKemServerState.project ready.initial.state, previous),
        (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots).1.2
      ready.initial.state.parsedAccepts ready.initial.state.server.sessions.length := by
    change History wire [] [] ready.initial.state.parsedAccepts ready.initial.state.server.sessions.length
    rw [shape.1, shape.2]
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.empty wire
  exact initial_program_history configuration ready.initial.created ready.initial.credential
    selected pairs publicKey challenge candidate selectedAccept policy refused bit work
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial
    (coldProduct (KemSK := KemSK) ((RegistrationNativeKemServerState.project ready.initial.state, previous),
      (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots).1 result initialized.1 history called

#guard_full_output_values initial_query_history includes [initial_ordinary_history, initial_challenge_history, initial_read_history]
#guard_full_output_values initial_program_history includes [initial_query_history, producer_program_invariant]
#guard_full_output_values physical_initial_program_history includes [initial_program_history, physical_product_cold, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_query_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_query_history
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_history
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_program_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_program_history

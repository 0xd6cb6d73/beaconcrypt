-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverTags
/-! Actual initial-client preservation through ordinary, refused and read branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "ViewSpec" => VSpec RootT ObsT source KemSK

private theorem forget_supported {WordState Value : Type}
    (word : QueryImpl ViewSpec (StateT WordState ProbComp)) (work : OracleComp ViewSpec Value)
    (before : WordState) (result : Value × WordState)
    (called : result ∈ support ((simulateQ word work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset word work before
  change result.1 ∈ support (Prod.fst <$> (simulateQ word work).run before)
  rw [support_map]
  exact ⟨result, called, rfl⟩

/-- Every actual interpreted callback result comes from the SAME original initial query tree. -/
theorem initial_source_supported {WordState : Type}
    (word : QueryImpl ViewSpec (StateT WordState ProbComp))
    (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (client : StateGI RootT source KemSK) (before : WordState)
    (result : (Combined).Range query × (StateGI RootT source KemSK × WordState))
    (called : result ∈ support ((stack (initialG lastOf refused bit) word query).run (client, before))) :
    ∃ actual, actual ∈ support ((simulateQ word ((initialG lastOf refused bit query).run client)).run before) ∧
      result = (actual.1.1, (actual.1.2, actual.2)) ∧
      actual.1 ∈ support ((initialG lastOf refused bit query).run client) := by
  rw [stack_apply] at called
  obtain ⟨actual, supported, same⟩ := mem_support_map_peel _ _ called
  exact ⟨actual, supported, same, forget_supported word _ before actual supported⟩

/-- Queries that do not capture a new challenge preserve the actual captured Dispatch. -/
theorem initial_selected_kept (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (client : StateGI RootT source KemSK) (result : (Combined).Range query × StateGI RootT source KemSK)
    (noCapture : ∀ session left right, query = .inl (.inr (.build session left right)) →
      ¬ (!client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right))
    (called : result ∈ support ((initialG lastOf refused bit query).run client)) :
    result.2.selected = client.selected := by
  cases query with
  | inl query =>
    cases query with
    | inl ordinary =>
      simp only [initialG, StateT.run] at called
      obtain ⟨actual, _supported, terminal⟩ := mem_support_bind_peel _ _ called
      have same := eq_of_mem_support_pure _ terminal
      cases same
      rfl
    | inr challenge =>
      cases challenge with
      | build session left right =>
        have refusedBuild := noCapture session left right rfl
        simp only [initialG, StateT.run, refusedBuild, ite_false] at called
        have same := eq_of_mem_support_pure _ called
        cases same
        rfl
  | inr request =>
    simp only [initialG, StateT.run] at called
    obtain ⟨actual, _supported, terminal⟩ := mem_support_bind_peel _ _ called
    have same := eq_of_mem_support_pure _ terminal
    cases same
    rfl
/-- An actual initial read preserves the original ledger, root map and snapshots via readT_fields. -/
theorem initial_read_fields {WordState : Type}
    (word : QueryImpl ViewSpec (StateT WordState ProbComp)) (refused : Option Nat) (bit : Bool)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : StateGI RootT source KemSK) (before : WordState)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      (StateGI RootT source KemSK × WordState))
    (called : result ∈ support ((stack (initialG lastOf refused bit) word (.inr request)).run (client, before))) :
    result.2.1.core.ledger = client.core.ledger ∧ result.2.1.core.roots = client.core.roots ∧
      result.2.1.core.snapshots = client.core.snapshots := by
  obtain ⟨actual, _supported, same, sourceSupported⟩ :=
    initial_source_supported word refused bit (.inr request) client before result called
  simp only [initialG, StateT.run] at sourceSupported
  obtain ⟨read, readSupport, terminal⟩ := mem_support_bind_peel _ _ sourceSupported
  have fields := readT_fields
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix client.transcript)
    refused request client.core read readSupport
  have clientEq := congrArg Prod.snd (eq_of_mem_support_pure _ terminal)
  clear called
  rw [same]
  change actual.1.2.core.ledger = client.core.ledger ∧ actual.1.2.core.roots = client.core.roots ∧
    actual.1.2.core.snapshots = client.core.snapshots
  rw [clientEq]
  exact fields

local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
section Word
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (ProductWordInv productWord product_word_step product_view_tokens)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {I P E R Error : Type} {base : OracleSpec I}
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
variable (budget : PqxdhDeploymentInterface.Budget)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry
local notation "Tagged" => LibState × (Nat → Option Message)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)

/-- Noncapturing initial calls retain producer-backed tags while preserving the actual Word invariant. -/
theorem initial_product_uncaptured (ready : Ready) (target : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (client : StateGI RootT source KemSK) (before : Tagged)
    (noCapture : ∀ session left right, query = .inl (.inr (.build session left right)) →
      ¬ (!client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right))
    (prior : ProductWordInv (setup := setup) before ∧ DispatchTags client before.1.2)
    (result : (Combined).Range query × (StateGI RootT source KemSK × Tagged))
    (called : result ∈ support ((stack (initialG lastOf refused bit)
      (productWord configuration budget ready target prepared candidate) query).run (client, before))) :
    ProductWordInv (setup := setup) result.2.2 ∧ DispatchTags result.2.1 result.2.2.1.2 := by
  obtain ⟨actual, supported, same, sourceSupported⟩ := initial_source_supported
    (productWord configuration budget ready target prepared candidate) refused bit query client before result called
  have maintained := product_programI configuration budget ready target prepared candidate
    ((initialG lastOf refused bit query).run client) before.1.2 before actual
    ⟨prior.1, List.prefix_refl _⟩ supported
  have selectedSame := initial_selected_kept refused bit query client actual.1 noCapture sourceSupported
  clear called
  rw [same]
  refine ⟨maintained.1, ?_⟩
  have oldTags : DispatchTags actual.1.2 before.1.2 := by
    intro held selected root found
    exact prior.2 held (selectedSame ▸ selected) root found
  apply dispatch_tags_mono _ oldTags
  intro entry member
  obtain ⟨tail, sameEntries⟩ := maintained.2
  rw [← sameEntries]
  exact List.mem_append_left _ member
/-- Every actual initial query preserves the captured token-producer association. -/
theorem initial_product_query (ready : Ready) (target : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (client : StateGI RootT source KemSK) (before : Tagged)
    (prior : ProductWordInv (setup := setup) before ∧ DispatchTags client before.1.2)
    (result : (Combined).Range query × (StateGI RootT source KemSK × Tagged))
    (called : result ∈ support ((stack (initialG lastOf refused bit)
      (productWord configuration budget ready target prepared candidate) query).run (client, before))) :
    ProductWordInv (setup := setup) result.2.2 ∧ DispatchTags result.2.1 result.2.2.1.2 := by
  cases query with
  | inl query =>
    cases query with
    | inl ordinary =>
      apply initial_product_uncaptured configuration budget ready target prepared candidate refused bit
        (.inl (.inl ordinary)) client before _ prior result called
      intro session left right same
      cases same
    | inr challenge =>
      cases challenge with
      | build session left right =>
        by_cases admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
        · exact initial_product_build configuration budget ready target prepared candidate refused bit
            session left right client before admitted prior.1 result called
        · apply initial_product_uncaptured configuration budget ready target prepared candidate refused bit
            (.inl (.inr (.build session left right))) client before _ prior result called
          intro otherSession otherLeft otherRight same
          cases same
          exact admitted
  | inr request =>
    apply initial_product_uncaptured configuration budget ready target prepared candidate refused bit
      (.inr request) client before _ prior result called
    intro session left right same
    cases same
/-- Adaptive initial programs preserve both the producer invariant and actual captured Dispatch tags. -/
theorem initial_product_program (ready : Ready) (target : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp Combined Value)
    (before : StateGI RootT source KemSK × Tagged) (result : Value × (StateGI RootT source KemSK × Tagged))
    (prior : ProductWordInv (setup := setup) before.2 ∧ DispatchTags before.1 before.2.1.2)
    (called : result ∈ support ((simulateQ (stack (initialG lastOf refused bit)
      (productWord configuration budget ready target prepared candidate)) work).run before)) :
    ProductWordInv (setup := setup) result.2.2 ∧ DispatchTags result.2.1 result.2.2.1.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query
    (stack (initialG lastOf refused bit) (productWord configuration budget ready target prepared candidate))
    (fun state => ProductWordInv (setup := setup) state.2 ∧ DispatchTags state.1 state.2.1.2)
    (fun query state invariant point supported => initial_product_query configuration budget ready target prepared candidate
      refused bit query state.1 state.2 invariant point supported) work before prior result called

/-- The initialized initial client needs only its actual internal producer invariant. -/
theorem initial_product_initialized (ready : Ready) (target : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp Combined Value) (before : Tagged)
    (result : Value × (StateGI RootT source KemSK × Tagged))
    (prior : ProductWordInv (setup := setup) before)
    (called : result ∈ support ((simulateQ (stack (initialG lastOf refused bit)
      (productWord configuration budget ready target prepared candidate)) work).run (initialClientGI, before))) :
    ProductWordInv (setup := setup) result.2.2 ∧ DispatchTags result.2.1 result.2.2.1.2 :=
  initial_product_program configuration budget ready target prepared candidate refused bit work (initialClientGI, before) result
    ⟨prior, dispatch_tags_none initialClientGI before.1.2 rfl⟩ called
#guard_full_output_values initial_source_supported includes [stack_apply, forget_supported]
#guard_full_output_values initial_read_fields includes [initial_source_supported, readT_fields]
#guard_full_output_values initial_product_query includes [initial_product_build, initial_product_uncaptured]
#guard_full_output_values initial_product_program includes [initial_product_query, OracleComp.simulateQ_run_preserves_inv_of_query]
#guard_full_output_values initial_product_initialized includes [initial_product_program, dispatch_tags_none]
end Word
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_source_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_source_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_selected_kept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_uncaptured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_uncaptured

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_initialized

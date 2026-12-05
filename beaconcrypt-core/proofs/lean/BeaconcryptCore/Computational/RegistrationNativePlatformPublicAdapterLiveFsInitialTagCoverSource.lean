-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverCoupling
/-! Erasing the actual initial client's private tags retains the same full source execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf tauT lastOf_compat)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (wordTG word_eraseG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_run stack_lower)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (Policy)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open PqxdhCorrelatedExtractFamily (Message)

private theorem stack_inner_projection {ιA ιB : Type} {A : OracleSpec ιA} {B : OracleSpec ιB}
    {C σ σ' Value : Type}
    (outer : QueryImpl A (StateT C (OracleComp B)))
    (inner' : QueryImpl B (StateT σ' ProbComp)) (inner : QueryImpl B (StateT σ ProbComp))
    (π : σ' → σ)
    (law : ∀ query state, Prod.map id π <$> (inner' query).run state = (inner query).run (π state))
    (work : OracleComp A Value) (client : C) (before : σ') :
    Prod.map id (Prod.map id π) <$> (simulateQ (stack outer inner') work).run (client, before) =
      (simulateQ (stack outer inner) work).run (client, π before) := by
  have transported := OracleComp.map_run_simulateQ_eq_of_query_map_eq inner' inner π law
    ((simulateQ outer work).run client) before
  rw [stack_run, stack_run] at transported
  have flat := congrArg (Functor.map (fun point : (Value × C) × σ => (point.1.1, (point.1.2, point.2)))) transported
  have eta : (fun point : Value × (C × σ) => (point.1, (point.2.1, point.2.2))) = id := by
    funext point
    rcases point with ⟨value, client, hidden⟩
    rfl
  have mapping : Prod.map id (Prod.map id π) =
      (fun point : Value × (C × σ') => (point.1, (point.2.1, π point.2.2))) := by
    funext point
    rcases point with ⟨value, current, hidden⟩
    rfl
  rw [mapping]
  simpa only [Functor.map_map, Prod.map, id_eq, eta, id_map] using flat

/-- All initial branches erase only the private tags, retaining the SAME source result and full private state. -/
theorem initial_tag_erasure {n : Nat} {KemSK P σ Value : Type} {source : RegistrationNativeMldsa.Source}
    (S : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ ProbComp))
    (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (refused : Option Nat) (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (before : StateGI RootT source KemSK) (privateState : σ) (tags : Nat → Option Message) :
    Prod.map id (Prod.map (projCI Prod.fst) Prod.fst) <$>
      (simulateQ (stack (initialG lastOf refused bit) (wordTG S trace created credential policy)) work).run
        (before, (privateState, tags)) =
      (simulateQ (stack (initialG lastFixed refused bit) (fun query => simulateQ S (lower created credential policy query))) work).run
        (projCI Prod.fst before, privateState) := by
  have outer := stack_lower (initialG lastOf refused bit) (initialG lastFixed refused bit)
    tauT (projCI Prod.fst)
    (fun query current => (RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_realize
      Prod.fst Prod.fst lastOf lastOf_compat refused bit query current).symm)
    (wordTG S trace created credential policy) work before (privateState, tags)
  have inner := stack_inner_projection (initialG lastFixed refused bit)
    (fun query => simulateQ (wordTG S trace created credential policy) (tauT query))
    (fun query => simulateQ S (lower created credential policy query)) Prod.fst
    (fun query current => word_eraseG S trace created credential policy query current)
    work (projCI Prod.fst before) (privateState, tags)
  have projected := congrArg (Functor.map (Prod.map id (Prod.map id Prod.fst))) outer
  have mapping : Prod.map id (Prod.map (projCI Prod.fst) Prod.fst) =
      (fun point : Value × (StateGI RootT source KemSK × (σ × (Nat → Option Message))) =>
        (point.1, (projCI Prod.fst point.2.1, point.2.2.1))) := by
    funext point
    rcases point with ⟨value, current, hidden, table⟩
    rfl
  rw [mapping]
  simpa only [Functor.map_map, Prod.map, id_eq] using projected.trans inner
/-- Whole initial erasure has the SAME original source client, full source state, and full inner result. -/
theorem initial_tag_source {n : Nat} {KemSK P σ Value : Type} {source : RegistrationNativeMldsa.Source}
    (S : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ ProbComp))
    (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (privateState : σ) (tags : Nat → Option Message) :
    Prod.map id (Prod.map (projCI Prod.fst) Prod.fst) <$>
      (simulateQ (stack (initialG lastOf (some target.2.val) bit) (wordTG S trace created credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target))) work).run
        (initialClientGI, (privateState, tags)) =
      (fun point : (Value × RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × σ =>
        (point.1.1, (projI point.1.2, point.2))) <$>
      (simulateQ S ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy created credential target) (some target.2.val) bit)
        work).run RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial)).run privateState := by
  have erased := initial_tag_erasure S trace created credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)
    (some target.2.val) bit work initialClientGI privateState tags
  have literal := initial_literal_stack created credential target bit S work
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial privateState
  have source_map : Prod.map id (Prod.map projI id) =
      (fun point : Value × (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK × σ) =>
        (point.1, (projI point.2.1, point.2.2))) := by
    funext point
    rcases point with ⟨value, current, hidden⟩
    rfl
  rw [source_map] at literal
  have result := erased.trans literal.symm
  rw [stack_run]
  simpa only [Functor.map_map] using result
section Concrete
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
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

/-- The concrete producer result erases to the SAME original initial source client and entire LibState. -/
theorem initial_product_source
    (budget : PqxdhDeploymentInterface.Budget) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (candidate : MlKemSharedSecret) (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    {Value : Type}
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value) :
    Prod.map id (Prod.map (projCI Prod.fst) Prod.fst) <$>
      (simulateQ (stack (initialG lastOf (some target.2.val) bit)
        (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productWord configuration budget ready target prepared candidate))
        (adversary ready.initial.public)).run (initialClientGI, coldProduct
          ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots) =
      (fun point : (Value × RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState =>
        (point.1.1, (projI point.1.2, point.2))) <$>
      libClientI configuration budget adversary previous ready target bit prepared candidate roots := by
  have sourceRun := initial_tag_source
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration ready.initial.created ready.initial.credential
      target.2.val prepared.pairs prepared.publicKey prepared.challenge candidate target.1.val)
    (fun state : LibState => state.1.1.1.2.2) ready.initial.created ready.initial.credential target bit
    (adversary ready.initial.public)
    (coldProduct ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none)) ∅ roots).1
    (fun _ => none)
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productWord, libClientI, coldProduct] at sourceRun ⊢
  convert sourceRun using 1
  rfl
section Physical
variable [AdapterServerConstructorPrimitive.Standard]
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract configuration.generator configuration.view (RegistrationNativeMldsa.generate source))

include objects serverEd ml in
/-- The actual physical initial run internally supplies CouplingI, without a caller coupling or frame premise. -/
theorem physical_initial_coupling (budget : PqxdhDeploymentInterface.Budget)
    {Value : Type} (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P) (bit : Bool) :
    CouplingI (n := n) configuration budget adversary identityIndex identifier rng previous bit := by
  intro packet ready returned target prepared _prepared y called
  let candidate : MlKemSharedSecret := default
  let roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots := default
  obtain ⟨point, pointSupported, _invariant, tags, same⟩ :=
    physical_uniform_product_supported (n := n) (views := views) (objects := objects) (ensureInit := ensureInit)
      (serverEd := serverEd) (ml := ml) configuration budget previous identityIndex identifier rng
      packet ready returned target bit prepared candidate roots adversary y called
  have projectedMember : (point.1, (projCI Prod.fst point.2.1, point.2.2.1)) ∈ support
      ((fun result : (Value × RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) × LibState =>
        (result.1.1, (projI result.1.2, result.2))) <$>
      libClientI configuration budget adversary previous ready target bit prepared candidate roots) := by
    rw [← initial_product_source configuration budget previous ready target bit prepared candidate roots adversary]
    rw [support_map]
    exact ⟨point, pointSupported, rfl⟩
  obtain ⟨result, resultSupported, equal⟩ := mem_support_map_peel _ _ projectedMember
  have fields := Prod.mk.inj equal
  have rest := Prod.mk.inj fields.2
  subst y
  refine ⟨candidate, roots, result, resultSupported, fields.1.symm, rest.1.symm, ?_⟩
  simpa only [rest.2] using tags
#guard_full_output_values initial_tag_erasure includes [RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_realize, word_eraseG]
#guard_full_output_values initial_tag_source includes [initial_tag_erasure, initial_literal_stack]
#guard_full_output_values initial_product_source includes [initial_tag_source]
#guard_full_output_values physical_initial_coupling includes [physical_uniform_product_supported, initial_product_source, mem_support_map_peel]
end Physical
end Concrete
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tag_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tag_erasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tag_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tag_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_coupling

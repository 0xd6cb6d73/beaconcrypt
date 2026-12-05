-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution
/-! Actual public knowledge receipts and every original repeated-test source snapshot share one full initialized execution. Erasing only the extra test snapshots gives the identical existing RootKnowledge sampler, while erasing public receipts gives the identical RootTestTrace sampler. This retains all actual reads, public alternatives, RootBook occurrences, source tape and both clocks without resampling or a caller whole-run equation. These private source provenance objects are not provided to a saved unknown-key CTX observer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)



abbrev State := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.State
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) configuration created credential) source KemSK
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)

noncomputable def erase (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential :=
  (before.1.1, before.2)

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
noncomputable def handler (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT (State (n := n) configuration created credential) ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.handler
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler configuration created credential correct serverKid bounds bit)
    (fun before => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.clock configuration created credential before.1)

/-- The exact existing current source/knowledge callback is obtained by erasing only extra test snapshots; its full public receipt tape and source result remain literal. -/
theorem query_knowledge (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Spec (source := source) (KemSK := KemSK)).Domain) (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$> (handler configuration created credential correct serverKid bounds bit query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler configuration created credential correct serverKid bounds bit query).run
        (erase configuration created credential before) := by
  have erased := congrArg (Functor.map (fun result => (result.1, result.2, before.2 ++
    [⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.clock configuration created credential before.1.1,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.clock configuration created credential result.2,
      ⟨query, result.1⟩⟩])))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.query_erase configuration created credential correct serverKid bounds bit query before.1)
  simpa only [handler, erase, RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.handler, StateT.run, Functor.map_map, Prod.map_def, id_eq] using erased

/-- Whole adaptive public knowledge and read histories have precisely the existing initialized source sampler after erasing only private test snapshots. -/
theorem program_knowledge (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$> (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler configuration created credential correct serverKid bounds bit) work).run
        (erase configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (erase configuration created credential)
    (query_knowledge configuration created credential correct serverKid bounds bit) work before

/-- Erasing public receipt instrumentation leaves the identical complete test-occurrence collector, with all actual source snapshots retained. -/
theorem program_trace (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler configuration created credential correct serverKid bounds bit) work).run before.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.program_erase _ _ work before

/-- The paired collector has exactly the literal original full source computation after erasing analysis metadata; source callbacks, disclosure-dependent continuation and every original public reply remain unchanged. -/
theorem program_source (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential result.2.1.1)) <$>
      (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceHandler configuration created serverKid bounds bit) work)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential before.1.1) := by
  have erased := congrArg (Functor.map (fun result => embed
    (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.physical configuration created credential result.2.1)))
      (program_knowledge configuration created credential correct serverKid bounds bit work before)
  simp only [Functor.map_map, erase] at erased
  exact erased.trans (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_source
    configuration created credential correct serverKid bounds bit work (erase configuration created credential before))

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Actual cold initialization internally gives all test occurrences both source root/position provenance and exact public handle/alternative scope in this same public-knowledge/read execution. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (handler configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit) work).run
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, []), []))) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Invariant configuration ready.initial.created ready.initial.credential result.2.1 ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Invariant configuration ready.initial.created ready.initial.credential result.2.1 := by
  have called : (result.1, result.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds bit) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, [])) := by
    rw [← program_trace configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit work
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, []), []), support_map]
    exact Set.mem_image_of_mem _ supported
  exact ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.initialized configuration correct
    objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds bit work (result.1, result.2.1) called,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.empty configuration ready.initial.created ready.initial.credential correct
      ready.initial.public.serverKeyId bounds bit work _ (result.1, result.2.1) called⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.query_knowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.query_knowledge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.program_knowledge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.program_knowledge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.program_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.program_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestKnowledge.initialized

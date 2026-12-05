-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagPin
/-! Original preparation, uniform interpretation and actual root log retain initial Server coverage. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open PqxdhCorrelatedExpand (RootSpec)
open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (uniformRun logged)

/-- Original uniform interpretation maps only its SAME actual returned value. -/
theorem initial_uniform_map {A B : Type} (f : A → B) (work : OracleComp RootSpec A) :
    uniformRun (f <$> work) = f <$> uniformRun work := by
  unfold uniformRun
  rw [simulateQ_map]
  change Prod.fst <$> ((f <$> simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl work).run ∅) =
    f <$> (Prod.fst <$> (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl work).run ∅)
  rw [StateT.run_map]
  simp only [Functor.map_map]

/-- Forgetting the actual root log retains the SAME original uniformly interpreted result. -/
theorem initial_uniform_log_forget {A : Type} (work : OracleComp RootSpec A) :
    Prod.fst <$> uniformRun (logged work) = uniformRun work := by
  rw [← initial_uniform_map, logged, RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget]

open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhCorrelatedExpand (RootSpec)
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

open RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (rootTag)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (uniformRun logged)
open PqxdhKemIndCca
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared


variable [AdapterServerConstructorPrimitive.Standard]
/-- The original sampled preparation and uniform run supply a SOME captured Server atom internally. -/
theorem physical_initial_uniform_atom
    (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
      (AdapterServerConstructorStartup.edCore ensureInit))
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P) (bit : Bool)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : Ready) (returned : packet.val.1.ready = some ready) (target : Session) (winning : Bool)
    (result : Bool × Option Message)
    (called : result ∈ support (uniformRun (initialTagged (n := n) configuration budget adversary guess previous ready target bit winning)))
    (accepted : result.1 = true) : ∃ message, result.2 = some message := by
  unfold initialTagged at called
  rw [initial_uniform_map] at called
  obtain ⟨point, pointSupported, rfl⟩ := mem_support_map_peel _ _ called
  let chosen : Fin (budget.create + 1) := ⟨target.2.val, target.2.isLt⟩
  change point ∈ support (uniformRun (initialPreparedRun setup checks
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
    budget.create chosen target.1.val ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
    (some target.2.val) bit (adversary ready.initial.public)
    (RegistrationNativeKemServerState.project ready.initial.state, previous))) at pointSupported
  rw [uniform_prepared] at pointSupported
  obtain ⟨prepared, preparedSupported, runSupported⟩ := mem_support_bind_peel _ _ pointSupported
  change point ∈ support (Prod.fst <$> taggedUniformI configuration budget adversary previous ready target bit prepared) at runSupported
  obtain ⟨y, ySupported, rfl⟩ := mem_support_map_peel _ _ runSupported
  exact physical_initial_selected_atom configuration budget adversary guess objects ensureInit serverEd
    identityIndex identifier rng previous bit packet ready returned target prepared preparedSupported y ySupported winning accepted

/-- Every successful original initial event has a selected message in its SAME actual root-query log. -/
theorem initial_tag_cover
    (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
      (AdapterServerConstructorStartup.edCore ensureInit))
    (qRead : Nat)
    (_bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P) (bit : Bool) :
    TagCoverI (n := n) configuration budget adversary guess identityIndex identifier rng previous bit := by
  clear _bounded qRead
  intro packet _packetSupported ready returned target winning result called accepted
  have erased : result.1 ∈ support (uniformRun (initialTagged (n := n) configuration budget adversary guess previous ready target bit winning)) := by
    rw [← initial_uniform_log_forget, support_map]
    exact ⟨result, called, rfl⟩
  obtain ⟨message, tagged⟩ := physical_initial_uniform_atom configuration budget adversary guess objects ensureInit serverEd
    identityIndex identifier rng previous bit packet ready returned target winning result.1 erased accepted
  refine ⟨message, tagged, ?_⟩
  exact initial_uniform_root_log_member setup checks
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
    budget.create target.2 target.1.val ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
    (some target.2.val) bit (adversary ready.initial.public)
    (RegistrationNativeKemServerState.project ready.initial.state, previous)
    (fun point => byteDecision setup.source canonical budget target winning (guess ready.initial.public) bit point.1 (projCI Prod.fst point.2.1))
    result called message tagged

#guard_full_output_values initial_uniform_map includes [StateT.run_map, simulateQ_map]
#guard_full_output_values initial_uniform_log_forget includes [initial_uniform_map, RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget]
#guard_full_output_values physical_initial_uniform_atom includes [RegistrationNativePlatformPublicAdapterLiveFsInitialTag.uniform_prepared, physical_initial_selected_atom]
#guard_full_output_values initial_tag_cover includes [physical_initial_uniform_atom, initial_uniform_root_log_member]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_log_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_log_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_uniform_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_uniform_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tag_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tag_cover

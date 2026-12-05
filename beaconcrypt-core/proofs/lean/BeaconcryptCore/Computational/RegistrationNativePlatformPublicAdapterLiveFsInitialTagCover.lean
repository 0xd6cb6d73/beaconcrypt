-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverCoverage
/-! Exact initial tested-root coverage and finite root-index split with no loss. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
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
/-- The actual count and SAME root-log coverage give a finite index for every successful initial event. -/
theorem initial_index_cover
    (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
      (AdapterServerConstructorStartup.edCore ensureInit))
    (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit winning : Bool) :
    ∀ result ∈ support (initialIndexed (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit winning),
      result.1 = true → result.2.isSome := by
  unfold initialIndexed RegistrationNativePlatformPublicAdapterLiveFsRootIndex.indexedOf
  apply RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_cover
  · intro packet _supported tagged matched
    obtain ⟨ready, _returned, rfl⟩ := Option.map_eq_some_iff.mp matched
    rw [tag_erase_initial]
    exact initial_literal_roots configuration budget adversary guess qRead bounded previous ready target bit winning
  · intro packet supported tagged matched result called accepted
    obtain ⟨ready, returned, rfl⟩ := Option.map_eq_some_iff.mp matched
    exact initial_tag_cover configuration budget adversary guess objects ensureInit serverEd qRead bounded
      identityIndex identifier rng previous bit packet supported ready returned target winning result called accepted

/-- The original initial true mass is exactly the sum of its actual finite root-index parts. -/
theorem initial_root_split
    (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
      (AdapterServerConstructorStartup.edCore ensureInit))
    (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootUniform (n := n) configuration
      identityIndex identifier rng previous budget adversary guess target bit winning] {true} =
      ∑ index : Fin (budget.accept + budget.finish),
        𝒟[initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning] {true} := by
  have split := RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.index_split
    (initialIndexed (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit winning)
    Prod.fst Prod.snd
    (initial_index_cover configuration budget adversary guess objects ensureInit serverEd qRead bounded
      identityIndex identifier rng previous target bit winning)
  rw [initial_erase] at split
  exact split

#guard_full_output_values initial_index_cover includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_cover, initial_literal_roots, initial_tag_cover]
#guard_full_output_values initial_root_split includes [RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.index_split, initial_index_cover, RegistrationNativePlatformPublicAdapterLiveFsInitialTag.initial_erase]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_index_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_index_cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_root_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_root_split

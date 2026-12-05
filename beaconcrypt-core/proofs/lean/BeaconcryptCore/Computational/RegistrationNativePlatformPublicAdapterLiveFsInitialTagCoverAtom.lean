-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverAssociation
/-! The actual captured initial dispatch identifies its SAME selected prepared Server atom. -/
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

/-- The fixed original preparation's actual full uniform result retains its captured designation prefix. -/
theorem initial_fixed_prepared_prefix (previous : P) (ready : Ready) (target : Session) (bit : Bool)
    (prepared : Prepared KemSK) (y)
    (called : y ∈ support (taggedUniformI configuration budget adversary previous ready target bit prepared)) :
    ∀ held, y.1.2.1.selected = some held →
      List.IsPrefix (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix y.1.2.1.transcript) := by
  apply initial_uniform_designation_prefix lastOf (some target.2.val) bit (adversary ready.initial.public)
    (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
      target.2.val prepared.pairs prepared.publicKey prepared.challenge target.1.val ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target))
    (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
      (RegistrationNativeKemServerState.project ready.initial.state, previous), fun _ => none) y.1
  change y.1 ∈ support (Prod.fst <$> taggedUniformI configuration budget adversary previous ready target bit prepared)
  rw [support_map]
  exact ⟨y, called, rfl⟩

variable [AdapterServerConstructorPrimitive.Standard]
/-- A true original byte decision supplies a SOME selected Server atom at the SAME actual full result. -/
theorem physical_initial_selected_atom
    (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
      (AdapterServerConstructorStartup.edCore ensureInit))
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P) (bit : Bool)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : Ready) (returned : packet.val.1.ready = some ready) (target : Session)
    (prepared : Prepared KemSK)
    (preparedSupported : prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2))
    (y) (called : y ∈ support (taggedUniformI configuration budget adversary previous ready target bit prepared))
    (winning : Bool)
    (accepted : byteDecision setup.source canonical budget target winning (guess ready.initial.public) bit
      y.1.1 (projCI Prod.fst y.1.2.1) = true) :
    ∃ message, dispatchTag y.1.2.1 = some message := by
  obtain ⟨held, chosen, root, rooted, publicKey, ordinal, key, lookup⟩ :=
    byte_decision_coordinates Prod.fst setup.source canonical budget target winning
      (guess ready.initial.public) bit y.1.1 y.1.2.1 accepted
  have coupling := physical_initial_coupling (n := n) (views := configuration.views) (objects := objects)
    (ensureInit := ensureInit) (serverEd := serverEd) (ml := configuration.mlGeneration)
    configuration budget adversary identityIndex identifier rng previous bit
  obtain ⟨candidate, roots, result, resultSupported, _sameValue, projected, tags⟩ :=
    coupling packet ready returned target prepared preparedSupported y called
  obtain ⟨saved, sourceChosen, _sameSession, roster, transcript⟩ :=
    initial_source_dispatch_fields Prod.fst result.1.2 y.1.2.1 projected held chosen
  have keyLookup : (saved.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[target.2.val]? = some publicKey := by
    rw [roster]
    exact lookup
  have matching := physical_initial_key_alignment configuration budget adversary identityIndex identifier rng previous bit
    packet ready returned target prepared preparedSupported candidate roots result resultSupported saved sourceChosen publicKey keyLookup
  obtain ⟨entry, present, handle, tagged⟩ := tags held chosen root rooted
  have live := physical_initial_lib_live (n := n) configuration objects ensureInit serverEd configuration.mlGeneration
    budget adversary identityIndex identifier rng previous bit
  have receipts := live packet ready returned target prepared candidate roots result resultSupported
  obtain ⟨admitted, retained⟩ := receipts.2 entry present
  have ordered := initial_fixed_prepared_prefix configuration budget adversary previous ready target bit prepared y called held chosen
  rw [← transcript] at ordered
  have coordinates := initial_entry_coordinates setup.source.crypto RegistrationNativeConcreteCodec.wire
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore)
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix result.1.2.transcript)
    held.session target.1.val publicKey entry ordered handle ordinal key retained
  have atom := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedAtom.selected_atom
    configuration ready.initial.created ready.initial.credential target.2.val prepared.pairs prepared.publicKey
    prepared.challenge candidate target.1.val entry (receipts.1 entry present) coordinates.1 (coordinates.2.trans matching)
  refine ⟨RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.binding.root.original, ?_⟩
  simp only [dispatchTag, capturedRoot, chosen, Option.bind_some, rooted]
  rw [tagged]
  simp only [rootTag, atom, ite_eq_left admitted]

#guard_full_output_values initial_fixed_prepared_prefix includes [initial_uniform_designation_prefix]
#guard_full_output_values physical_initial_selected_atom includes [physical_initial_coupling, physical_initial_key_alignment, physical_initial_lib_live, initial_entry_coordinates, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedAtom.selected_atom]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_fixed_prepared_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_fixed_prepared_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_selected_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_selected_atom

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptProducer
/-! The actual initial producer receipts retain original verification and public designation jointly. -/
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
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK}
local notation "Model" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "LibState" => (Model × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) ×
  List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "History" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History
local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire

variable {E R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "Client" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK
local notation "Prefix" => RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix

/-- Original accepted-key verification and actual designation receipts hold at the SAME physical full result. -/
theorem physical_initial_verified_receipts [AdapterServerConstructorPrimitive.Standard]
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
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n) configuration
      ready.initial.created ready.initial.credential selected pairs publicKey challenge candidate selectedAccept result.2.2 ∧
    ∀ entry ∈ result.2.2,
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original ∧
      ∃ raw, PqxdhDeploymentTranscript.acceptOf (Prefix result.1.2.transcript) entry.binding.handle = some raw ∧
        PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw =
          some (RegistrationRootInput.candidate entry.binding.context.packet) ∧
        RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
          (Prefix result.1.2.transcript) entry.binding.handle = some entry.ordinal ∧
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate entry.binding.context.packet) =
          some (RegistrationRootInput.identity entry.binding.context.authenticated.registration,
            RegistrationRootInput.keys entry.binding.context.authenticated.registration) := by
  have facts := physical_initial_receipt_facts configuration selected pairs publicKey challenge candidate
    objects ensureInit serverEd ml previous identityIndex identifier rng packet ready returned
    selectedAccept policy refused bit work roots result called
  have joint := physical_initial_program_history configuration selected pairs publicKey challenge candidate
    objects ensureInit serverEd ml previous identityIndex identifier rng packet ready returned
    selectedAccept policy refused bit work roots result called
  have verified := initial_cold_receipt_verification configuration ready.initial.created ready.initial.credential
    selected pairs publicKey challenge candidate selectedAccept policy refused bit work
    ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none))
    ∅ roots RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial result called
  refine ⟨facts.1, ?_⟩
  intro entry present
  obtain ⟨admitted, raw, accepted, parsed, ordinal⟩ := facts.2 entry present
  have retained : entry.binding ∈ result.2.1.2.retained := by
    rw [← joint.1.2.2]
    exact List.mem_map_of_mem present
  exact ⟨admitted, raw, accepted, parsed, ordinal, verified.2 entry.binding retained⟩

/-- The SAME physical startup and actual original initial program supply LibLiveI internally. -/
theorem physical_initial_lib_live [AdapterServerConstructorPrimitive.Standard]
    (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
      (AdapterServerConstructorStartup.edCore ensureInit))
    (ml : AdapterServerConstructorGeneration.MldsaContract configuration.generator configuration.view (RegistrationNativeMldsa.generate source))
    (budget : PqxdhDeploymentInterface.Budget) {Value : Type}
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P) (bit : Bool) :
    LibLiveI (n := n) configuration budget adversary identityIndex identifier rng previous bit := by
  intro packet ready returned target prepared actualCandidate roots result called
  exact physical_initial_verified_receipts configuration target.2.val prepared.pairs prepared.publicKey prepared.challenge actualCandidate
    objects ensureInit serverEd ml previous identityIndex identifier rng packet ready returned target.1.val
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy ready.initial.created ready.initial.credential target)
    (some target.2.val) bit (adversary ready.initial.public) roots result called

#guard_full_output_values physical_initial_verified_receipts includes [physical_initial_receipt_facts, physical_initial_program_history, initial_cold_receipt_verification]
#guard_full_output_values physical_initial_lib_live includes [physical_initial_verified_receipts, initial_cold_receipt_verification]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_verified_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_verified_receipts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_lib_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_lib_live

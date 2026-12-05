-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptProgram
/-! Same-result initial designation receipts retain structural admission and the exact public candidate. -/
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

/-- Every actual retained producer entry inherits admission from the SAME reached producer invariant. -/
theorem producer_entry_admitted (before : LibState)
    (invariant : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (entry : Entry) (present : entry ∈ before.2) :
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original := by
  have retained : entry.binding ∈ before.1.2.retained := by
    rw [← invariant.2.2]
    exact List.mem_map_of_mem present
  exact invariant.1.2.1.2 entry.binding retained

/-- The SAME initial designation receipt decodes to the producer's literal four-field public candidate. -/
theorem history_receipt_candidate (transcript : List PqxdhDeploymentInterface.Entry) (entries : List Entry)
    (parsed allocated : Nat) (history : History wire transcript entries parsed allocated)
    (entry : Entry) (present : entry ∈ entries) :
    ∃ raw, PqxdhDeploymentTranscript.acceptOf transcript entry.binding.handle = some raw ∧
      PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw =
        some (RegistrationRootInput.candidate entry.binding.context.packet) ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript entry.binding.handle = some entry.ordinal := by
  obtain ⟨raw, found, decoded, ordinal⟩ := history.receipts entry present
  refine ⟨raw, found, ?_, ordinal⟩
  have parsed : RegistrationNativeWire.readInit canonical raw = some entry.binding.context.packet := decoded
  simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
    RegistrationNativeWire.ledgerCodec, parsed, Option.pure_def, RegistrationRootInput.candidate]
  rfl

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
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service

/-- SAME physical startup internally supplies admission and public designation receipts for every actual producer. -/
theorem physical_initial_receipt_facts [AdapterServerConstructorPrimitive.Standard]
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
          (Prefix result.1.2.transcript) entry.binding.handle = some entry.ordinal := by
  have invariant := physical_initial_program_history configuration selected pairs publicKey challenge candidate
    objects ensureInit serverEd ml previous identityIndex identifier rng packet ready returned
    selectedAccept policy refused bit work roots result called
  have live := initial_program_cold_live configuration ready.initial.created ready.initial.credential
    selected pairs publicKey challenge candidate selectedAccept policy refused bit work
    ((RegistrationNativeKemServerState.project ready.initial.state, previous), (RegistrationNativeSecretWordKemPool.empty, none))
    ∅ roots result called
  refine ⟨live.1, ?_⟩
  intro entry present
  exact ⟨producer_entry_admitted result.2 invariant.1 entry present,
    history_receipt_candidate _ _ _ _ invariant.2 entry present⟩

#guard_full_output_values producer_entry_admitted includes [List.mem_map_of_mem]
#guard_full_output_values history_receipt_candidate includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History.receipts]
#guard_full_output_values physical_initial_receipt_facts includes [physical_initial_program_history, initial_program_cold_live, producer_entry_admitted, history_receipt_candidate]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_entry_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_entry_admitted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.history_receipt_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.history_receipt_candidate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_receipt_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.physical_initial_receipt_facts

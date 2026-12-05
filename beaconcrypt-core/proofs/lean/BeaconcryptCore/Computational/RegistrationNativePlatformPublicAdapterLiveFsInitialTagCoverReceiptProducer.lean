-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptInvariant
/-! Verification follows the SAME selected producer and initial adaptive program. -/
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
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "S" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service (n := n) configuration created credential
  selected pairs publicKey challenge candidate
local notation "Client" => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK
local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)
private def producer_verified (crypto : Pqxdh.Crypto) (state : LibState) : Prop :=
  (∀ context, state.1.2.context = some context →
    PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate context.packet) =
      some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
  ∀ binding ∈ state.1.2.retained,
    PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate binding.context.packet) =
      some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration)
local notation "Verified" => producer_verified setup.source.crypto

private theorem selected_query_verification (selectedAccept : Nat) (query : (Indexed).Domain)
    (before : LibState) (actual : (Indexed).Range query × LibState)
    (prior : Verified before) (called : actual ∈ support (((S selectedAccept) query).run before)) :
    Verified actual.2 := by
  have erased := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase
    configuration created credential selected pairs publicKey challenge candidate
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query) query before
  change Prod.map id Prod.fst <$> (((S selectedAccept) query).run before) = _ at erased
  have mapped : (actual.1, actual.2.1) ∈ support
      (Prod.map id Prod.fst <$> (((S selectedAccept) query).run before)) := by
    rw [support_map]
    exact ⟨actual, called, rfl⟩
  rw [erased] at mapped
  exact retained_program_verification configuration created credential selected pairs publicKey challenge candidate
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)
    before.1 (actual.1, actual.2.1) prior mapped

/-- Original verification is preserved through the SAME selected adaptive producer result. -/
theorem selected_program_verification (selectedAccept : Nat) {Value : Type}
    (work : OracleComp Indexed Value) (before : LibState) (actual : Value × LibState)
    (prior : ((∀ context, before.1.2.context = some context →
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
        some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
    ∀ binding ∈ before.1.2.retained,
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
        some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration)))
    (called : actual ∈ support ((simulateQ (S selectedAccept) work).run before)) : ((∀ context, actual.2.1.2.context = some context →
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
        some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
    ∀ binding ∈ actual.2.1.2.retained,
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
        some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration)) := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query (S selectedAccept) Verified
    (by
      intro query current invariant reached supported
      exact selected_query_verification configuration created credential selected pairs publicKey challenge candidate
        selectedAccept query current reached invariant supported)
    work before prior actual called

/-- The SAME initial adaptive source retains original verification at its actual full producer poststate. -/
theorem initial_program_verification (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (client : Client) (before : LibState) (actual : (Value × Client) × LibState)
    (prior : ((∀ context, before.1.2.context = some context →
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
        some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
    ∀ binding ∈ before.1.2.retained,
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
        some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration)))
    (called : actual ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run client)).run before)) :
    ((∀ context, actual.2.1.2.context = some context →
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
        some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
    ∀ binding ∈ actual.2.1.2.retained,
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
        some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration)) := by
  exact selected_program_verification configuration created credential selected pairs publicKey challenge candidate
    selectedAccept ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run client)
    before actual prior called

/-- The actual cold producer supplies receipt verification internally for the original initial client. -/
theorem initial_cold_receipt_verification (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat) (bit : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := source) (KemSK := KemSK)) Value)
    (wordBase : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase
      (T := RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (client : Client) (actual : (Value × Client) × LibState)
    (called : actual ∈ support ((simulateQ (S selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler created credential policy refused bit) work).run client)).run
        (coldProduct (KemSK := KemSK) (wordBase.1, (wordBase.2.1, none)) cache roots).1)) : ((∀ context, actual.2.1.2.context = some context →
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
        some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
    ∀ binding ∈ actual.2.1.2.retained,
      PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
        some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration)) := by
  exact initial_program_verification configuration created credential selected pairs publicKey challenge candidate
    selectedAccept policy refused bit work client
    (coldProduct (KemSK := KemSK) (wordBase.1, (wordBase.2.1, none)) cache roots).1 actual
    ⟨(fun _ impossible => nomatch impossible), (fun _ impossible => nomatch impossible)⟩ called

#guard_full_output_values selected_program_verification includes [selected_query_verification, retained_program_verification]
#guard_full_output_values initial_program_verification includes [selected_program_verification, retained_program_verification]
#guard_full_output_values initial_cold_receipt_verification includes [initial_program_verification, retained_program_verification]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.selected_program_verification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.selected_program_verification

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_verification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_verification

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_receipt_verification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_receipt_verification

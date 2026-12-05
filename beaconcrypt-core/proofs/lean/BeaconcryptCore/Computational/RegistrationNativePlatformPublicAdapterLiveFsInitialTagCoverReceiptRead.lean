-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptFrames
/-! Actual getter and KEM-read routes retain the receipt History coordinates. -/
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

/-- The original opening getter retains all three actual receipt-History coordinates. -/
theorem producer_get_history_fields (selectedAccept : Nat) (before : LibState)
    (result : RegistrationNativeKemServerState.State n source × LibState)
    (called : result ∈ support ((S selectedAccept (.inl (.inr (.inl ())))).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source
    configuration created credential selected pairs publicKey challenge candidate selectedAccept before] at called
  simp only [support_pure, Set.mem_singleton_iff] at called
  subst result
  exact ⟨rfl, rfl, rfl⟩

/-- The actual private-pool read retains producer entries/counters/sessions while keeping its real pool and trace poststate. -/
theorem producer_kem_history_fields (selectedAccept handle : Nat) (before : LibState)
    (result : Option KemSK × LibState)
    (called : result ∈ support ((S selectedAccept (.inr handle)).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation,
    RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions,
    StateT.run, Functor.map_map, List.drop_length, List.map_nil, List.append_nil] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact ⟨rfl, rfl, rfl⟩

private theorem answer_history_fields (selectedAccept : Nat) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (opening : RegistrationNativeKemServerState.State n source) (before : LibState)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × LibState)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer created credential refused request opening)).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  cases request with
  | beacon index field =>
    cases field with
    | kem =>
      cases present : opening.beacons[index]? with
      | none =>
        simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, present,
          simulateQ_pure, StateT.run_pure] at called
        have equal := eq_of_mem_support_pure _ called
        cases equal
        exact ⟨rfl, rfl, rfl⟩
      | some owner =>
        by_cases live : RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner
        · simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, present,
            ite_eq_left live] at called
          by_cases blocked : refused = some owner.kemHandle
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem,
              ite_eq_left blocked, simulateQ_pure, StateT.run_pure] at called
            have equal := eq_of_mem_support_pure _ called
            cases equal
            exact ⟨rfl, rfl, rfl⟩
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem,
              ite_eq_right blocked, simulateQ_map, simulateQ_spec_query, StateT.run_map] at called
            obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
            exact producer_kem_history_fields configuration created credential selected pairs publicKey challenge candidate
              selectedAccept owner.kemHandle before point supported
        · simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, present,
            ite_eq_right live, simulateQ_pure, StateT.run_pure] at called
          have equal := eq_of_mem_support_pure _ called
          cases equal
          exact ⟨rfl, rfl, rfl⟩
    | prekey | oneTime =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer,
        simulateQ_pure, StateT.run_pure] at called
      have equal := eq_of_mem_support_pure _ called
      cases equal
      exact ⟨rfl, rfl, rfl⟩
  | identity owner | mldsa owner | tokenRoot session | tokenInput session | sendChain owner | receiveChain owner | skipped owner sequence =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer,
      simulateQ_pure, StateT.run_pure] at called
    have equal := eq_of_mem_support_pure _ called
    cases equal
    exact ⟨rfl, rfl, rfl⟩

private theorem lower_read_history_fields (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : Lower) (before : LibState)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × Lower) × LibState)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential policy refused request).run client)).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient, StateT.run,
    simulateQ_bind, simulateQ_spec_query] at called
  obtain ⟨opening, got, rest⟩ := mem_support_bind_peel _ _ called
  have opened := producer_get_history_fields configuration created credential selected pairs publicKey challenge candidate
    selectedAccept before opening got
  by_cases stopped : policy client.ledger.ledger.transcript opening.1 request
  · simp only [ite_eq_left stopped] at rest
    have equal := eq_of_mem_support_pure _ rest
    cases equal
    exact opened
  · simp only [ite_eq_right stopped, simulateQ_bind, simulateQ_pure] at rest
    obtain ⟨answer, answered, terminal⟩ := mem_support_bind_peel _ _ rest
    have equal := eq_of_mem_support_pure _ terminal
    cases equal
    have replied := answer_history_fields configuration created credential selected pairs publicKey challenge candidate
      selectedAccept refused request opening.1 opening.2 answer answered
    exact ⟨replied.1.trans opened.1, replied.2.1.trans opened.2.1, replied.2.2.trans opened.2.2⟩

/-- The original transcript-parametric read preserves SAME designation History through all reply/stop branches. -/
theorem initial_read_history (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : Client) (before : LibState)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × Client) × LibState)
    (history : History wire (Prefix client.transcript) before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead created credential policy refused request).run client)).run before)) :
    History wire (Prefix result.1.2.transcript) result.2.2
      result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientRead, StateT.run,
    simulateQ_bind, simulateQ_pure] at called
  obtain ⟨point, supported, terminal⟩ := mem_support_bind_peel _ _ called
  have equal := eq_of_mem_support_pure _ terminal
  cases equal
  have fields := lower_read_history_fields configuration created credential selected pairs publicKey challenge candidate
    selectedAccept (fun _ opening asked => policy client.transcript opening asked) refused request client.lower before point supported
  rw [fields.1, fields.2.1, fields.2.2]
  exact history

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_get_history_fields includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_kem_history_fields includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.lower_read_history_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_get_history_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_get_history_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_kem_history_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_kem_history_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_read_history

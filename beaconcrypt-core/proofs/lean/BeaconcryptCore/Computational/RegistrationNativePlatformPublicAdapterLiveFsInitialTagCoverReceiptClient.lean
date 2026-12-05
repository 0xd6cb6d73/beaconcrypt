-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceipt
/-! Original initial callbacks preserve their actual designation transcript History. -/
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

omit material platform ed primitives [PublicWrapperPlatform.Allocator]
  [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto in
private theorem ordinary_nonaccept_history
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (actual : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query)
    (client : Client) (entries : List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry)
    (parsed allocated : Nat)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow (.inl query))
    (history : History wire (Prefix client.transcript) entries parsed allocated) :
    History wire (Prefix (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary query actual client).transcript)
      entries parsed allocated := by
  cases query with
  | inl coin =>
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry, List.append_nil] using history
  | inr command =>
    cases command with
    | accept raw => exact False.elim allowed
    | create edPin mlPin keyId =>
      simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry,
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project] using
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept wire
          (Prefix client.transcript) entries parsed allocated
          ⟨.inl (.inr (.create (TranscriptAuthParts.absSlice edPin) keyId)), actual⟩ rfl (fun _ => rfl) history)
    | bundle owner =>
      simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry,
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project] using
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept wire
          (Prefix client.transcript) entries parsed allocated
          ⟨.inl (.inr (.bundle owner)), actual⟩ rfl (fun _ => rfl) history)
    | build session payload | finish owner raw | hmac key message | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend owner plaintext | beaconRaw owner raw =>
      simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry, List.append_nil] using history


private theorem ordinary_nonaccept_from_low (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (client : Client) (before : LibState)
    (point : (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query × Lower) × LibState)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept.NonAcceptLow (.inl query))
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History wire (Prefix client.transcript) before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : point ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl query)).run client.lower)).run before)) :
    History wire (Prefix (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary query point.1.1
      { client with lower := point.1.2, sourceOrdinal := client.sourceOrdinal + 1 }).transcript)
      point.2.2 point.2.1.1.1.1.1.parsedAccepts point.2.1.1.1.1.1.server.sessions.length := by
  have quiet := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientQuiet.query_quiet
    configuration created credential selected pairs publicKey challenge candidate selectedAccept none
    (.inl query) client.lower before point allowed prior called
  rw [quiet.1, quiet.2.1, quiet.2.2]
  exact ordinary_nonaccept_history query point.1.1
    { client with lower := point.1.2, sourceOrdinal := client.sourceOrdinal + 1 }
    before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length allowed history

/-- Every original ordinary callback updates the SAME initial designation History at its full poststate. -/
theorem initial_ordinary_history (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (client : Client) (before : LibState)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × Client) × LibState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (history : History wire (Prefix client.transcript) before.2 before.1.1.1.1.1.parsedAccepts before.1.1.1.1.1.server.sessions.length)
    (called : result ∈ support ((simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary query).run client)).run before)) :
    History wire (Prefix result.1.2.transcript) result.2.2
      result.2.1.1.1.1.1.parsedAccepts result.2.1.1.1.1.1.server.sessions.length := by
  have normal : (simulateQ (S selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary query).run client)).run before =
      (fun point : (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query × Lower) × LibState =>
        ((RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query point.1.1,
          RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary query point.1.1
            { client with lower := point.1.2, sourceOrdinal := client.sourceOrdinal + 1 }), point.2)) <$>
      (simulateQ (S selectedAccept)
        ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow none (.inl query)).run client.lower)).run before := by
    simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientOrdinary, StateT.run,
      simulateQ_bind, simulateQ_pure, map_eq_pure_bind]
    rfl
  rw [normal] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  cases query with
  | inl coin =>
    exact ordinary_nonaccept_from_low configuration created credential selected pairs publicKey challenge candidate
      selectedAccept (.inl coin) client before point True.intro prior history supported
  | inr command =>
    cases command with
    | accept raw =>
      have extended := low_accept_history_at configuration created credential selected pairs publicKey challenge candidate
        selectedAccept raw client.lower before point prior (Prefix client.transcript) history supported
      simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.afterOrdinary,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry,
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project] using extended
    | create edPin mlPin keyId | bundle owner | build session payload | finish owner raw | hmac key message | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend owner plaintext | beaconRaw owner raw =>
      exact ordinary_nonaccept_from_low configuration created credential selected pairs publicKey challenge candidate
        selectedAccept _ client before point True.intro prior history supported

/-- Every actual indexed producer program preserves its full source invariant at the SAME reached state. -/
theorem producer_program_invariant {Value : Type} (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
      (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : LibState) (result : Value × LibState)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before)
    (called : result ∈ support ((simulateQ (S selectedAccept) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) result.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query (S selectedAccept)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup))
    (fun query current invariant reached supported =>
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.query_invariant
        configuration created credential selected pairs publicKey challenge candidate
        selectedAccept query current reached invariant supported)
    work before prior result called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinary_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.low_accept_history_at, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.ordinary_nonaccept_from_low]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_program_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.query_invariant, OracleComp.simulateQ_run_preserves_inv_of_query]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinary_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_ordinary_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_program_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.producer_program_invariant

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerRootsFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptClientAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Actual private reads preserve producer chronology, native allocation positions and the complete public ledger while retaining policy stops and reveal effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))



local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "WordState" => (ModelState × Receipt)



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)



local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential selected pairs publicKey challenge candidate


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual optional KEM reveal preserves the parser counter, allocated session positions and exact producer entries while retaining its original reply and backend. -/
theorem reveal_frame (selectedAccept : Nat) (handle : Nat) (before : WordState × List Entry)
    (result : Option KemSK × (WordState × List Entry))
    (called : result ∈ support ((selectedService selectedAccept (.inr handle)).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  have original : (result.1, result.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) false))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inr handle))).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase configuration created credential
      selected pairs publicKey challenge candidate false (.inr handle) before, support_map]
    exact Set.mem_image_of_mem (Prod.map id Prod.fst) called
  have erased : (result.1, result.2.1.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) false)
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inr handle))).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase _ _ before.1, support_map]
    exact Set.mem_image_of_mem (Prod.map id Prod.fst) original
  have sessions := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.program_sessions
    setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) false
    _ before.1.1 (result.1, result.2.1.1)
    (by simp [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet]) erased
  have count := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_counter
    setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) false
    (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) before.1.1 (result.1, result.2.1.1) erased
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.reveal_same
    configuration created credential selected pairs publicKey challenge candidate false handle before result called,
    count, congrArg List.length sessions⟩
private def ReadRoute : (Indexed).Domain → Prop
  | .inl (.inr (.inl _)) => True
  | .inr _ => True
  | _ => False

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem read_query_frame (selectedAccept : Nat) (query : (Indexed).Domain) (allowed : ReadRoute query)
    (before : WordState × List Entry) (result : (Indexed).Range query × (WordState × List Entry))
    (called : result ∈ support ((selectedService selectedAccept query).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  rcases query with ((low | (get | post)) | handle)
  · exact False.elim allowed
  · rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source configuration created credential
      selected pairs publicKey challenge candidate selectedAccept before] at called
    cases (mem_support_pure_iff _ _).mp called
    exact ⟨rfl, rfl, rfl⟩
  · exact False.elim allowed
  · exact reveal_frame configuration created credential selected pairs publicKey challenge candidate selectedAccept handle before result called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem read_program_frame {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value)
    (before : WordState × List Entry) (result : Value × (WordState × List Entry))
    (allowed : work.AllQueriesSatisfy (ReadRoute (n := n) (source := source) (KemSK := KemSK)))
    (called : result ∈ support ((simulateQ (selectedService selectedAccept) work).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    exact ⟨rfl, rfl, rfl⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    exact (let stepped := read_query_frame configuration created credential selected pairs publicKey challenge candidate selectedAccept query allowed.1 before (reply, middle) first;
      let kept := ih reply middle result (allowed.2 reply) rest;
      ⟨kept.1.trans stepped.1, kept.2.1.trans stepped.2.1, kept.2.2.trans stepped.2.2⟩)

omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
private theorem answer_read_route (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (opening : RegistrationNativeKemServerState.State n source) :
    (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer (KemSK := KemSK)
      created credential refused request opening).AllQueriesSatisfy
      (ReadRoute (n := n) (source := source) (KemSK := KemSK)) := by
  cases request
  all_goals try exact allQueriesSatisfy_pure _ _
  case beacon index field =>
    cases field
    all_goals try exact allQueriesSatisfy_pure _ _
    case kem =>
      cases found : opening.beacons[index]?
      all_goals simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, found,
        allQueriesSatisfy_pure]
      case some owner =>
        by_cases live : RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner = true
        all_goals simp only [live, ite_true, Bool.false_eq_true, ite_false, allQueriesSatisfy_pure]
        by_cases denied : refused = some owner.kemHandle
        all_goals simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem, denied,
          allQueriesSatisfy_def, isQueryBound_map_iff, isQueryBound_query_iff, ReadRoute]


omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
private theorem client_read_route
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) :
    ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead
      created credential policy refused request).run clientBefore).AllQueriesSatisfy
      (ReadRoute (n := n) (source := source) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead, StateT.run]
  apply allQueriesSatisfy_bind (by simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient, ReadRoute])
  intro opening
  by_cases stopped : policy clientBefore.ledger.ledger.transcript opening request = true
  · simpa only [stopped, ite_true] using (allQueriesSatisfy_pure (none, { clientBefore with flag := true })
      (ReadRoute (n := n) (source := source) (KemSK := KemSK)))
  · simpa only [stopped, Bool.false_eq_true, ite_false] using
      (allQueriesSatisfy_bind (answer_read_route created credential refused request opening)
        (fun reply => allQueriesSatisfy_pure
          (reply, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead request reply clientBefore)
          (ReadRoute (n := n) (source := source) (KemSK := KemSK))))



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual private read preserves producer chronology and allocation positions; policy stops and optional failed/refused reveals retain their actual effects and replies. -/
theorem client_read_frame (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential policy refused request).run clientBefore)).run before)) :
    result.2.2 = before.2 ∧ result.2.1.1.1.1.1.parsedAccepts = before.1.1.1.1.1.parsedAccepts ∧
      result.2.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.server.sessions.length :=
  read_program_frame configuration created credential selected pairs publicKey challenge candidate selectedAccept _ before result
    (client_read_route created credential policy refused request clientBefore) called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal private read leaves the entire native/original public ledger unchanged. -/
theorem client_read_ledger (selectedAccept : Nat)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : WordState × List Entry)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × (WordState × List Entry))
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential policy refused request).run clientBefore)).run before)) :
    result.1.2.ledger = clientBefore.ledger := by
  change result ∈ support ((simulateQ (selectedService selectedAccept) (do
    let opening ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
    if policy clientBefore.ledger.ledger.transcript opening request then
      pure (none, { clientBefore with flag := true })
    else do
      let reply ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer created credential refused request opening
      pure (reply, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead request reply clientBefore))).run before) at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨opening, middle⟩, got, continued⟩ := called
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    cases continued; rfl
  · simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      mem_support_pure_iff] at continued
    obtain ⟨⟨reply, after⟩, answered, same⟩ := continued
    cases same
    rfl


#guard_full_output_values reveal_frame includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase, RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.program_sessions, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_counter, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.reveal_same]
#guard_full_output_values client_read_frame includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source, reveal_frame]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead includes [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.reveal_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.reveal_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptReadFrame.client_read_ledger

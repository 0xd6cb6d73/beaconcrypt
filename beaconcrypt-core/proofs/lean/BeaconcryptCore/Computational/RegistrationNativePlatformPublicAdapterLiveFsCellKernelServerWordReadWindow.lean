-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordClientWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
/-! Actual masked-client reads and their optional pool reveals preserve the selected getter window, including refusal, stopped policies and absent replies. No native Get purity or pool-trace equality is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
variable (selectedAccept : Nat)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root



local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
  (n := n) (source := source) (KemSK := KemSK)
local notation "indexedService" => fun query => simulateQ
  (modelService (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
  (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)


private theorem reveal_window (handle : Nat) (before : ModelState)
    (result : Option KemSK × ModelState) (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((indexedService (.inr handle)).run before)) :
    PhaseWindow selectedAccept result.2 := by
  have counter : result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := root_model_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root false
    (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) before result called
  exact fun reached => (ordinary_model_query_phase setup nativeAmbient selected pairs publicKey challenge candidate root
    (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) before result called).trans (prior (counter ▸ reached))


private def ReadRoute : (Indexed).Domain → Prop
  | .inl (.inr (.inl _)) => True
  | .inr _ => True
  | _ => False

private theorem read_query_window (query : (Indexed).Domain) (readOnly : ReadRoute query)
    (before : ModelState) (result : (Indexed).Range query × ModelState)
    (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((indexedService query).run before)) :
    PhaseWindow selectedAccept result.2 := by
  rcases query with ((low | (get | post)) | handle)
  · exact False.elim readOnly
  · rw [show (indexedService (.inl (.inr (.inl get)))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1,
        (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)) from
      client_get setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept before] at called
    exact ((mem_support_pure_iff _ _).mp called) ▸ prior
  · exact False.elim readOnly
  · exact reveal_window setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
      handle before result prior called


private theorem read_program_window {Value : Type} (work : OracleComp Indexed Value)
    (before : ModelState) (result : Value × ModelState)
    (quiet : work.AllQueriesSatisfy (ReadRoute (n := n) (source := source) (KemSK := KemSK))) (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((simulateQ indexedService work).run before)) :
    PhaseWindow selectedAccept result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simpa only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] using called ▸ prior
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    exact let ⟨⟨reply, middle⟩, first, rest⟩ := called
      let conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
      ih reply middle result (conditions.2 reply)
        (read_query_window setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
          query conditions.1 before (reply, middle) prior first) rest


omit primitives in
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


omit primitives in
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


/-- Every actual private read, including stopped/refused/absent replies, preserves the selected getter window with its whole source backend. -/
theorem client_read_window
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : ModelState)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × ModelState)
    (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((simulateQ indexedService
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead
        created credential policy refused request).run clientBefore)).run before)) :
    PhaseWindow selectedAccept result.2 :=
  read_program_window setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
    _ before result (client_read_route created credential policy refused request clientBefore) prior called

#guard_full_output_values client_read_window includes [client_get, root_model_counter, ordinary_model_query_phase]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead includes [
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer includes [
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem,
  RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
  RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_read_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_read_window

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame
/-! Actual root-model agreement primitive callbacks preserve the native Server session roster. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame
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
variable (exposed : Bool)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root exposed


def Safe : (WordSpec).Domain → Prop
  | .inl (.inl (.primitive _)) => True
  | .inr _ => True
  | _ => False

/-- Each reached agreement primitive or private root callback preserves the native session roster. -/
theorem quiet_query (query : (WordSpec).Domain) (before : ModelState)
    (result : (WordSpec).Range query × ModelState) (safe : Safe (n := n) (source := source) (E := E) (KemSK := KemSK) query)
    (called : result ∈ support ((modelService query).run before)) : result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | rootQuery) | hmacQuery)
  case inl =>
    rcases ambientQuery with nativeQuery | currentQuery
    case inr => exact False.elim safe
    case inl =>
      cases nativeQuery with
      | primitive q =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at called
        obtain ⟨actual, first, same⟩ := called
        cases same
        simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
          RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
          RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
          StateT.run, support_map, Set.mem_image] at first
        obtain ⟨native, sampled, same⟩ := first
        cases same
        exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.primitive_sessions setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer q before.1.1 native sampled
      | _ => exact False.elim safe
  case inr.inl.inl.inl =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at called
    obtain ⟨actual, sampled, same⟩ := called
    cases same
    change actual ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).wordKernel (.inl (.inl otherQuery))).run before.1) at sampled
    rw [(RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).word_other otherQuery] at sampled
    obtain ⟨native, reached, same⟩ := mem_support_map_peel _ _ sampled
    cases same
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.primitive_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer otherQuery before.1.1 native reached
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at called
    obtain ⟨actual, sampled, same⟩ := called
    cases same
  all_goals try rfl
  all_goals cases exposed
  all_goals try simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, StateT.lift, StateT.monad_pure_def, StateT.pure, Bool.false_eq_true, ite_false, ite_true,
    bind_pure_comp, Functor.map_map, mem_support_pure_iff] at sampled
  all_goals try (cases sampled; rfl)
  all_goals exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ sampled
    congrArg (fun result : _ × WordState => result.2.1.1.server.sessions) same)


/-- Any adaptive agreement-primitive program preserves the native Server roster. -/
theorem quiet_program {Value : Type} (work : OracleComp WordSpec Value) (before : ModelState)
    (result : Value × ModelState)
    (safe : work.AllQueriesSatisfy (Safe (n := n) (source := source) (E := E) (KemSK := KemSK)))
    (called : result ∈ support ((simulateQ modelService work).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at safe
    exact (ih reply middle result (safe.2 reply) rest).trans
      (quiet_query setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before (reply, middle) safe.1 first)

omit primitives in
private theorem agreement_core_safe (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore
      (n := n) (source := source) (E := E) (KemSK := KemSK) checks query).AllQueriesSatisfy
      (Safe (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  rcases query with ⟨request, word⟩
  cases request
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
    simulateQ_spec_query, simulateQ_pure, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    allQueriesSatisfy_query_iff, allQueriesSatisfy_pure, Safe]
  case encapsulate key =>
    cases key
    all_goals dsimp only
    all_goals first | exact allQueriesSatisfy_pure _ _ | split
    all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
      simulateQ_map, simulateQ_pure,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      allQueriesSatisfy_def, isQueryBound_map_iff, isQueryBound_query_iff, Safe]

/-- Every actual logged Server agreement callback preserves the native session roster under arbitrary root replies and root-cache effects. -/
theorem agreement_query_sessions (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (before : ModelState)
    (result : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨logged, first, rest⟩ := called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (fun state => {state with server := {state.server with world := {state.server.world with
      requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded query.1}}}) before,
    mem_support_pure_iff] at first
  have loggedSessions : logged.2.1.1.1.server.sessions = before.1.1.1.server.sessions :=
    congrArg (fun result : Unit × ModelState => result.2.1.1.1.server.sessions) first
  exact (quiet_program setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    _ logged.2 result (agreement_core_safe (n := n) (source := source) (E := E) (KemSK := KemSK) checks query) rest).trans loggedSessions

/-- Arbitrary adaptive Server agreement continuations preserve the native session roster, with every primitive/root reply and complete private cache state. -/
theorem agreement_program_sessions {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks) work)).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  rw [← QueryImpl.simulateQ_compose] at called
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (modelService ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
    (fun current => current.1.1.1.server.sessions = before.1.1.1.server.sessions)
    (fun query current prior result supported =>
      (agreement_query_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query current result supported).trans prior)
    work before rfl result called

#guard_full_output_values agreement_program_sessions includes [agreement_query_sessions]
#guard_full_output_values agreement_query_sessions includes [quiet_program, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify]
#guard_full_output_values quiet_program includes [quiet_query]
#guard_full_output_values quiet_query includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.primitive_sessions]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.Safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.Safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.quiet_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.quiet_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.quiet_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.quiet_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.agreement_query_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.agreement_query_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.agreement_program_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.agreement_program_sessions

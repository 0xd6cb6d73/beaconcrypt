-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Actual Server agreement and parsed-entry counters are derived for the native word service with arbitrary private root replies. No real-root source law is transported into a random-root execution. -/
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
variable (exposed : Bool)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root exposed

private def CounterQuiet : (WordSpec).Domain → Prop
  | .inl (.inl (.put _)) => False
  | _ => True

private theorem quiet_query_counter (query : (WordSpec).Domain) (before : ModelState)
    (result : (WordSpec).Range query × ModelState) (quiet : CounterQuiet query)
    (called : result ∈ support ((modelService query).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  have counted := root_model_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed query before result called
  rcases query with (nativeQuery | currentQuery) | kernel
  all_goals try exact counted
  cases nativeQuery
  all_goals first | exact counted | exact False.elim quiet

private theorem quiet_program_counter {Value : Type} (work : OracleComp WordSpec Value)
    (before : ModelState) (result : Value × ModelState) :
    work.AllQueriesSatisfy (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) →
    result ∈ support ((simulateQ modelService work).run before) →
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    intro _quiet called
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    exact congrArg (fun result : Value × ModelState => result.2.1.1.1.parsedAccepts) called
  | query_bind query next ih =>
    intro quiet called
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    exact (ih reply middle result (quiet.2 reply) rest).trans
      (quiet_query_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before (reply, middle) quiet.1 first)

omit primitives in
private theorem agreement_core_quiet (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore
      (n := n) (source := source) (E := E) (KemSK := KemSK) checks query).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  rcases query with ⟨request, word⟩
  cases request
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
    simulateQ_spec_query, simulateQ_pure, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    allQueriesSatisfy_query_iff, allQueriesSatisfy_pure, CounterQuiet]
  case encapsulate key =>
    cases key
    all_goals dsimp only
    all_goals first | exact allQueriesSatisfy_pure _ _ | split
    all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
      simulateQ_map, simulateQ_pure,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      allQueriesSatisfy_def, isQueryBound_map_iff, isQueryBound_query_iff, CounterQuiet]

/-- Every actual logged Server agreement callback preserves the parsed selector under arbitrary root replies and root-cache effects. -/
theorem agreement_query_counter (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (before : ModelState)
    (result : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨logged, first, rest⟩ := called
  rw [root_model_modify setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (fun state => {state with server := {state.server with world := {state.server.world with
      requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded query.1}}}) before,
    mem_support_pure_iff] at first
  have loggedCount : logged.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts :=
    congrArg (fun result : Unit × ModelState => result.2.1.1.1.parsedAccepts) first
  exact (quiet_program_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    _ logged.2 result (agreement_core_quiet (n := n) (source := source) (E := E) (KemSK := KemSK) checks query) rest).trans loggedCount

/-- Arbitrary adaptive Server agreement continuations preserve the source parsed selector, with every primitive/root reply and complete private cache state. -/
theorem agreement_program_counter {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks) work)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  rw [← QueryImpl.simulateQ_compose] at called
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (modelService ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
    (fun current => current.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts)
    (fun query current prior result supported =>
      (agreement_query_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query current result supported).trans prior)
    work before rfl result called

private theorem begin_counter (authenticated : registration.AuthenticatedInit) (before : ModelState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at called
  rw [root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before] at called
  simp only [pure_bind] at called
  split at called
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    exact congrArg (fun result : _ × ModelState => result.2.1.1.1.parsedAccepts) called
  · exact agreement_program_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      _ (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) result called

private def CounterKept {Value : Type} (work : OracleComp WordSpec Value) : Prop :=
  ∀ (before : ModelState) (result : Value × ModelState), result ∈ support ((simulateQ modelService work).run before) →
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts

local notation "Kept" => CounterKept (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem pure_counter_kept {Value : Type} (value : Value) :
    CounterKept (n := n) setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (pure value) := by
  intro before result called
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
  exact congrArg (fun result : Value × ModelState => result.2.1.1.1.parsedAccepts) called

private theorem bind_counter_kept {A B : Type} (work : OracleComp WordSpec A)
    (next : A → OracleComp WordSpec B) (first : Kept work) (later : ∀ value, Kept (next value)) :
    Kept (work >>= next) := by
  intro before result called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  exact let ⟨middle, started, continued⟩ := called
    (later middle.1 middle.2 result continued).trans (first before middle started)

private theorem quiet_counter_kept {Value : Type} (work : OracleComp WordSpec Value)
    (quiet : work.AllQueriesSatisfy (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK))) :
    Kept work :=
  fun before result called => quiet_program_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    work before result quiet called

omit primitives in
private theorem finishWord_quiet (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord
      (n := n) (source := source) (E := E) (KemSK := KemSK) result).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  cases result <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
    allQueriesSatisfy_pure]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finish]
  split <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, CounterQuiet]


private theorem get_counter_kept : Kept RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get :=
  quiet_counter_kept setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed _
    (by simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, CounterQuiet])

private theorem current_counter_kept (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Kept (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current query) :=
  quiet_counter_kept setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed _
    (by simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, CounterQuiet])

local notation "keep_bind" => bind_counter_kept (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "keep_pure" => pure_counter_kept (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "keep_get" => get_counter_kept (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "keep_current" => current_counter_kept (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "keep_quiet" => quiet_counter_kept (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "keep_begin" => begin_counter (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem afterAuthentication_counter_kept (authenticated : registration.AuthenticatedInit) :
    Kept (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication
  refine keep_bind _ _ keep_get ?_
  intro before
  split
  · exact keep_pure _
  · exact keep_bind _ _ (keep_current .reserve) (fun admitted => match admitted with
      | false => keep_pure _
      | true => keep_bind _ _ (keep_begin authenticated)
        (fun result => keep_quiet _ (finishWord_quiet result)))

private theorem afterPin_counter_kept (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Kept (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin) :=
  match pin with
  | .fail _ => keep_pure _
  | .div => keep_pure _
  | .ok .None => keep_pure _
  | .ok (.Some pin) => keep_bind _ _ (keep_current (.authenticate pin packet))
      (fun checked => match checked with
      | .fail _ => keep_pure _
      | .div => keep_pure _
      | .ok (_, .Accepted authenticated) => afterAuthentication_counter_kept setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed authenticated
      | .ok (_, .HashRequested _) => keep_pure _
      | .ok (_, .Ed25519VerificationRequested _) => keep_pure _
      | .ok (_, .Rejected) => keep_pure _)

private theorem accept_counter_kept (packet : registration.InitPacket) :
    Kept (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet) :=
  keep_bind _ _ (keep_current .pin)
    (afterPin_counter_kept setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet)

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain

/-- Every actual parsed Accept increments its source selector exactly once, including all failures, with arbitrary private root replies and complete root-cache effects. -/
theorem typedAccept_counter (packet : registration.InitPacket) (before : ModelState)
    (result : RustM (Option Nat) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + 1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨entered, first, rest⟩ := called
  rw [root_model_modify setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (fun state => {state with parsedAccepts := state.parsedAccepts + 1}) before, mem_support_pure_iff] at first
  exact (accept_counter_kept setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    packet entered.2 result rest).trans
    (congrArg (fun result : Unit × ModelState => result.2.1.1.1.parsedAccepts) first)

#guard_full_output_values agreement_query_counter includes [root_model_modify, root_model_counter]
#guard_full_output_values agreement_program_counter includes [agreement_query_counter]
#guard_full_output_values typedAccept_counter includes [root_model_modify, agreement_program_counter]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.accept]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.finish includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.agreement_query_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.agreement_query_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.agreement_program_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.agreement_program_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_counter

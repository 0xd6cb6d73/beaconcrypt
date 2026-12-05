-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordModelPhase
/-! Actual native metadata commits preserve the parsed selector around Beacon lifecycle callbacks, with the real installed Get mask and arbitrary private root/cache replies. -/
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


/-- The actual Beacon current-state commit preserves the parsed selector and all failure-independent native metadata. -/
theorem native_commit_counter {Value : Type}
    (body : (Value × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
        (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at called
  simp only [root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before, pure_bind] at called
  simp only [root_model_put setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed,
    pure_bind, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
  exact congrArg (fun result : Value × ModelState => result.2.1.1.1.parsedAccepts) called

omit primitives in
private theorem noPut_simulate {J Value : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp WordSpec))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  OracleComp.inductionOn (C := fun part => (simulateQ implementation part).AllQueriesSatisfy CounterQuiet)
    (fun _ => allQueriesSatisfy_pure _ _)
    (fun query _next ih => allQueriesSatisfy_bind (safe query) ih) work

omit primitives in
private theorem world_noPut {Auxiliary Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work quiet).run owners).run environment).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  noPut_simulate _ (fun _ => by simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, CounterQuiet]) _

omit primitives in
private theorem primitive_noPut (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  match query with
  | .inl (.inl _) => noPut_simulate _
      (fun _ => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins, CounterQuiet]) _
  | .inl (.inr _) => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, CounterQuiet]
  | .inr _ => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, CounterQuiet]

omit primitives in
private theorem agreement_noPut {Auxiliary : Type}
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime query).run environment).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  exact (isQueryBound_map_iff _ _ () _ _).2
    (noPut_simulate _ (primitive_noPut setup owner oneTime) _)

omit primitives in
private theorem agreement_program_noPut {Auxiliary Value : Type}
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  OracleComp.inductionOn
    (C := fun part => ∀ current : RegistrationWorldAgreementCompiler.EnvState Auxiliary,
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) part).run current).AllQueriesSatisfy CounterQuiet)
    (fun _ _ => allQueriesSatisfy_pure _ _)
    (fun query _next ih current => allQueriesSatisfy_bind (agreement_noPut setup owner oneTime query current)
      (fun reply => ih reply.1 reply.2)) work environment

omit primitives in
private theorem afterAuthentication_noPut {Auxiliary : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication (n := n) (E := E) setup wire index owner oneTime authenticated).run owners).run environment).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  allQueriesSatisfy_bind (agreement_program_noPut setup owner oneTime _ environment)
    (fun agreed => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _) owners agreed.2)

omit primitives in
private theorem choice_noPut {Auxiliary : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) setup wire index owner oneTime reply).run owners).run environment).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  match reply with
  | .fail _ => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | .div => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | .ok (.Err (.Rejected _)) => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment
  | .ok (.Err (.Aborted _)) => world_noPut _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | .ok (.Ok authenticated) => afterAuthentication_noPut setup wire index owner oneTime authenticated owners environment

omit primitives in
private theorem active_noPut {Auxiliary : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active (n := n) (E := E) setup wire index owner oneTime pending aborted packet).run owners).run environment).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  allQueriesSatisfy_bind (world_noPut _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment)
    (fun checked => choice_noPut setup wire index owner oneTime checked.1.1 checked.1.2 checked.2)

omit primitives in
private theorem finish_body_noPut {Auxiliary : Type} (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) setup wire index packet).run owners).run environment).AllQueriesSatisfy
      (CounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => exact allQueriesSatisfy_pure _ _
  | some owner =>
    cases phase : owner.phase
    all_goals simp only [phase, StateT.run_pure, allQueriesSatisfy_pure]
    case initSent pending oneTime =>
      cases abortedEq : pending.aborted_state
      all_goals first | exact allQueriesSatisfy_pure _ _ | exact active_noPut setup wire index owner oneTime pending _ packet owners environment

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain

/-- Complete actual Finish retains the parsed selector on all owner, phase, authentication and failure branches, including its native opening and final current-state commit. -/
theorem finish_counter (finishWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : ModelState) (result : RustM (Option Pqxdh.Bytes) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup finishWire index packet)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  change result ∈ support ((simulateQ modelService (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup finishWire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before) at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, simulateQ_spec_query] at called
  exact let ⟨opening, got, ⟨body, finished, committed⟩⟩ := called
    (native_commit_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      body.1 body.2 result committed).trans
      ((quiet_program_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        _ opening.2 body
        (finish_body_noPut setup finishWire index packet opening.1.beacons (RegistrationWorldAgreementCompiler.erase opening.1.server.world)) finished).trans
        (quiet_query_counter setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
          (.inl (.inl .get)) before opening True.intro got))

local notation "LiteralSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Literal" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)
local notation "compileLiteral" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile

private def SourceCounterQuiet : (LiteralSpec).Domain → Prop
  | .inl (.inl (.inl (.put _))) => False
  | _ => True

omit primitives in
private theorem source_noPut_simulate {J Value : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp LiteralSpec))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy
      (SourceCounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy
      (SourceCounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  OracleComp.inductionOn (C := fun part => (simulateQ implementation part).AllQueriesSatisfy SourceCounterQuiet)
    (fun _ => allQueriesSatisfy_pure _ _)
    (fun query _next ih => allQueriesSatisfy_bind (safe query) ih) work

/-- A private proof interpretation of the literal source. Every branch executes the actual word model; excluded roots/getters/decapsulations have no claimed literal-source correspondence. -/
private noncomputable def literalService : QueryImpl LiteralSpec (StateT ModelState ProbComp)
  | .inl (.inl query) => modelService (.inl query)
  | .inl (.inr (.inl .create)) => modelService (.inr (.inl (.inl (.inr (.inl .create)))))
  | .inl (.inr (.inl (.reveal handle))) => modelService (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))
  | .inl (.inr (.inl (.decapsulate handle ciphertext))) => Option.map (RegistrationNativeSecretWord.Word.eval candidate) <$>
      modelService (.inr (.inl (.inl (.inr (.inl (.decapsulate handle ciphertext))))))
  | .inl (.inr (.inr key)) => Prod.map id (RegistrationNativeSecretWord.Word.eval candidate) <$>
      modelService (.inr (.inl (.inl (.inr (.inr key)))))
  | .inr (.inl request) => modelService (.inr (.inl (.inr (request, .literal candidate))))
  | .inr (.inr query) => modelService (.inr (.inr query))

local notation "sourceInterpreter" => literalService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem literal_query_source
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    simulateQ modelService (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery query) =
      sourceInterpreter query.val :=
  match query with
  | ⟨.inl (.inl _), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      literalService, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl .create)), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      literalService, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl (.reveal _))), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      literalService, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl (.decapsulate _ _))), valid⟩ => False.elim valid
  | ⟨.inl (.inr (.inr _)), valid⟩ => False.elim valid
  | ⟨.inr (.inl _), valid⟩ => False.elim valid
  | ⟨.inr (.inr _), _⟩ => by simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery,
      literalService, simulateQ_spec_query]

private theorem literal_program_source {Value : Type} (work : OracleComp LiteralSpec Value)
    (safe : work.AllQueriesSatisfy Literal) :
    simulateQ modelService (compileLiteral work safe) = simulateQ sourceInterpreter work := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
  rw [← QueryImpl.simulateQ_compose]
  have same : (modelService ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery) =
      (sourceInterpreter ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery) :=
    funext (fun query => by
      simpa only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery, simulateQ_spec_query] using
        (literal_query_source setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed query))
  rw [same, QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source]

private theorem mapped_model_counter {Value : Type} (query : (WordSpec).Domain)
    (observe : (WordSpec).Range query → Value) (before : ModelState) (result : Value × ModelState)
    (quiet : CounterQuiet query)
    (called : result ∈ support ((observe <$> modelService query).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  simp only [StateT.run_map] at called
  exact let ⟨actual, supported, same⟩ := mem_support_map_peel _ _ called
    (congrArg (fun value : Value × ModelState => value.2.1.1.1.parsedAccepts) same).trans
      (quiet_query_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before actual quiet supported)

local notation "keep_model_query" => quiet_query_counter (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "keep_model_map" => mapped_model_counter (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem source_query_counter (query : (LiteralSpec).Domain) :
    ∀ (before : ModelState) (result : (LiteralSpec).Range query × ModelState),
      SourceCounterQuiet query → result ∈ support ((sourceInterpreter query).run before) →
      result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts :=
  match query with
  | .inl (.inl (.inl .get)) => fun before result _ called => keep_model_query (.inl (.inl .get)) before result True.intro called
  | .inl (.inl (.inl (.put _))) => fun _ _ safe _ => False.elim safe
  | .inl (.inl (.inl (.authenticate packet))) => fun before result _ called => keep_model_query (.inl (.inl (.authenticate packet))) before result True.intro called
  | .inl (.inl (.inl (.retain accepted))) => fun before result _ called => keep_model_query (.inl (.inl (.retain accepted))) before result True.intro called
  | .inl (.inl (.inl (.world query))) => fun before result _ called => keep_model_query (.inl (.inl (.world query))) before result True.intro called
  | .inl (.inl (.inl (.primitive query))) => fun before result _ called => keep_model_query (.inl (.inl (.primitive query))) before result True.intro called
  | .inl (.inl (.inr query)) => fun before result _ called => keep_model_query (.inl (.inr query)) before result True.intro called
  | .inl (.inr (.inl .create)) => fun before result _ called => keep_model_query (.inr (.inl (.inl (.inr (.inl .create))))) before result True.intro called
  | .inl (.inr (.inl (.reveal handle))) => fun before result _ called => keep_model_query (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) before result True.intro called
  | .inl (.inr (.inl (.decapsulate handle ciphertext))) => fun before result _ called =>
      keep_model_map (.inr (.inl (.inl (.inr (.inl (.decapsulate handle ciphertext)))))) _ before result True.intro called
  | .inl (.inr (.inr key)) => fun before result _ called =>
      keep_model_map (.inr (.inl (.inl (.inr (.inr key))))) _ before result True.intro called
  | .inr (.inl request) => fun before result _ called => keep_model_query (.inr (.inl (.inr (request, .literal candidate)))) before result True.intro called
  | .inr (.inr query) => fun before result _ called => keep_model_query (.inr (.inr query)) before result True.intro called

private theorem source_program_counter {Value : Type} (work : OracleComp LiteralSpec Value)
    (before : ModelState) (result : Value × ModelState) :
    work.AllQueriesSatisfy (SourceCounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) →
    result ∈ support ((simulateQ sourceInterpreter work).run before) →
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
      (source_query_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before (reply, middle) quiet.1 first)



omit primitives in
private theorem trusted_source_noPut {Value : Type}
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E)) work).AllQueriesSatisfy
      (SourceCounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  apply source_noPut_simulate
  rintro (world | (other | (pool | key)))
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
    QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceCounterQuiet]

private theorem source_beacon_counter {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ sourceInterpreter
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemBeaconCompiler.beacon work)))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := called
  have bodyCount : body.2.1.1.1.parsedAccepts = opening.2.1.1.1.parsedAccepts :=
    source_program_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      _ opening.2 body
      (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld, QueryImpl.simulateQ_compose] using
        (trusted_source_noPut (source := source) (E := E)
          ((work.run opening.1.beacons).run (RegistrationWorldAgreementCompiler.erase opening.1.server.world)))) ran
  simp only [literalService] at readCurrent
  rw [root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    body.2, mem_support_pure_iff] at readCurrent
  cases readCurrent
  simp only [literalService, root_model_put setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed,
    mem_support_pure_iff] at committed
  cases committed
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  exact (congrArg (fun value : Value × ModelState => value.2.1.1.1.parsedAccepts) ended).trans
    (bodyCount.trans (source_query_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (.inl (.inl (.inl .get))) before opening True.intro got))

attribute [local irreducible] RegistrationNativeKemBeaconCompiler.beacon RegistrationNativeBeaconFrontend.create

/-- The actual complete typed constructor keeps the parsed selector, including all failed native construction and storage branches, under arbitrary private roots. -/
theorem create_counter (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : ModelState) (result : RustM (Option Nat) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire (.inr (.create edPin mlPin keyId)))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts :=
  source_beacon_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId) before result
    ((congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Nat)) => result ∈ support (execution.run before))
      (literal_program_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire (.inr (.create edPin mlPin keyId)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire (.inr (.create edPin mlPin keyId)) True.intro))).mp called)

omit primitives in
private theorem bundle_query_noPut
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source) query)).AllQueriesSatisfy
      (SourceCounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  cases query with
  | inl trusted =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld, QueryImpl.compose, simulateQ_spec_query] using
      (trusted_source_noPut (source := source) (E := E)
        (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query trusted) :
          OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)
            ((RegistrationNativeBeaconFrontend.Trusted n KemSK).Range trusted)))
  | inr request =>
    simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceCounterQuiet]

omit primitives in
private theorem bundle_body_noPut {Value : Type}
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source)) work)).AllQueriesSatisfy
      (SourceCounterQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  simpa only [QueryImpl.simulateQ_compose] using
    (source_noPut_simulate
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.embed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler)
      (bundle_query_noPut (n := n) (source := source) (E := E) (KemSK := KemSK)) work)

private theorem source_bundle_counter (index : Nat) (before : ModelState)
    (result : RustM (Option Pqxdh.Bytes) × ModelState)
    (called : result ∈ support ((simulateQ sourceInterpreter
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup index))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := called
  have bodyCount : body.2.1.1.1.parsedAccepts = opening.2.1.1.1.parsedAccepts :=
    source_program_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      _ opening.2 body
      (bundle_body_noPut (source := source)
        (((RegistrationNativePlatformGenericBundle.program E setup source index).run opening.1.beacons).run
          (RegistrationWorldAgreementCompiler.erase opening.1.server.world))) ran
  simp only [literalService] at readCurrent
  rw [root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    body.2, mem_support_pure_iff] at readCurrent
  cases readCurrent
  simp only [literalService, root_model_put setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed,
    mem_support_pure_iff] at committed
  cases committed
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  exact (congrArg (fun value : RustM (Option Pqxdh.Bytes) × ModelState => value.2.1.1.1.parsedAccepts) ended).trans
    (bodyCount.trans (source_query_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (.inl (.inl (.inl .get))) before opening True.intro got))

attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemBundle.program

/-- The actual complete typed Bundle callback keeps the parsed selector through its trusted/writer body and current-state commit, including every failed publication. -/
theorem bundle_counter (index : Nat) (before : ModelState) (result : RustM (Option Pqxdh.Bytes) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire (.inr (.bundle index)))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts :=
  source_bundle_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed index before result
    ((congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Pqxdh.Bytes)) => result ∈ support (execution.run before))
      (literal_program_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire (.inr (.bundle index)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire (.inr (.bundle index)) True.intro))).mp called)

#guard_full_output_values native_commit_counter includes [root_model_get, root_model_put]
#guard_full_output_values finish_counter includes [native_commit_counter, root_model_counter]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit includes [
  RegistrationWorldAgreementCompiler.join]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish includes [
  RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
  RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish includes [
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice,
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication includes [
  RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon,
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word]

#guard_full_output_values create_counter includes [literal_program_source, source_beacon_counter]
#guard_full_output_values bundle_counter includes [literal_program_source, source_bundle_counter]
#guard_full_output_values literal_program_source includes [literal_query_source,
  RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source]
#guard_full_output_values literalService includes [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
  RegistrationNativeSecretWord.Word.eval]
#guard_full_output_values RegistrationNativeKemBeaconCompiler.beacon includes [RegistrationNativeKemServerInterface.get,
  RegistrationNativeKemServerInterface.put, RegistrationNativeKemBeaconCompiler.trusted, RegistrationWorldAgreementCompiler.join]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalKemBundle.program includes [RegistrationNativeKemServerInterface.get,
  RegistrationNativeKemServerInterface.put, RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler, RegistrationWorldAgreementCompiler.join]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.native_commit_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.native_commit_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.finish_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.finish_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.create_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.create_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.bundle_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.bundle_counter

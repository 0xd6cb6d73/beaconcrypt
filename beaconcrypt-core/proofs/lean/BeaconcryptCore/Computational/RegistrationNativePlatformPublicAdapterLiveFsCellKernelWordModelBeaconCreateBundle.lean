-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordNativeCounter
/-! Actual native metadata commits preserve the parsed selector around Beacon lifecycle callbacks, with the real installed Get mask and arbitrary private root/cache replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet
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

local notation "LiteralSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Literal" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)
local notation "compileLiteral" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile

private def SourceQuiet : (LiteralSpec).Domain → Prop
  | .inl (.inl (.inl .get)) | .inl (.inl (.inl (.world _))) | .inl (.inl (.inl (.primitive _)))
  | .inl (.inl (.inr (.writer _))) => True
  | .inl (.inl _) => False
  | _ => True

omit primitives in
private theorem source_noPut_simulate {J Value : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp LiteralSpec))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy
      (SourceQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy
      (SourceQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  OracleComp.inductionOn (C := fun part => (simulateQ implementation part).AllQueriesSatisfy SourceQuiet)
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

private theorem mapped_model_sessions {Value : Type} (query : (WordSpec).Domain)
    (observe : (WordSpec).Range query → Value) (before : ModelState) (result : Value × ModelState)
    (quiet : Quiet query)
    (called : result ∈ support ((observe <$> modelService query).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [StateT.run_map] at called
  exact let ⟨actual, supported, same⟩ := mem_support_map_peel _ _ called
    (congrArg (fun value : Value × ModelState => value.2.1.1.1.server.sessions) same).trans
      (root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before actual quiet supported)

local notation "keep_model_query" => root_model_sessions (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "keep_model_map" => mapped_model_sessions (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem source_query_sessions (query : (LiteralSpec).Domain) :
    ∀ (before : ModelState) (result : (LiteralSpec).Range query × ModelState),
      SourceQuiet query → result ∈ support ((sourceInterpreter query).run before) →
      result.2.1.1.1.server.sessions = before.1.1.1.server.sessions :=
  match query with
  | .inl (.inl (.inl .get)) => fun before result _ called => keep_model_query (.inl (.inl .get)) before result True.intro called
  | .inl (.inl (.inl (.put _))) => fun _ _ safe _ => False.elim safe
  | .inl (.inl (.inl (.authenticate _))) => fun _ _ safe _ => False.elim safe
  | .inl (.inl (.inl (.retain _))) => fun _ _ safe _ => False.elim safe
  | .inl (.inl (.inl (.world query))) => fun before result _ called => keep_model_query (.inl (.inl (.world query))) before result True.intro called
  | .inl (.inl (.inl (.primitive query))) => fun before result _ called => keep_model_query (.inl (.inl (.primitive query))) before result True.intro called
  | .inl (.inl (.inr query)) => match query with
    | .writer request => fun before result _ called => keep_model_query (.inl (.inr (.writer request))) before result True.intro called
    | .pin => fun _ _ safe _ => False.elim safe
    | .authenticate _ _ => fun _ _ safe _ => False.elim safe
    | .reserve => fun _ _ safe _ => False.elim safe
    | .retain _ => fun _ _ safe _ => False.elim safe
    | .build _ _ => fun _ _ safe _ => False.elim safe
    | .record _ => fun _ _ safe _ => False.elim safe
  | .inl (.inr (.inl .create)) => fun before result _ called => keep_model_query (.inr (.inl (.inl (.inr (.inl .create))))) before result True.intro called
  | .inl (.inr (.inl (.reveal handle))) => fun before result _ called => keep_model_query (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) before result True.intro called
  | .inl (.inr (.inl (.decapsulate handle ciphertext))) => fun before result _ called =>
      keep_model_map (.inr (.inl (.inl (.inr (.inl (.decapsulate handle ciphertext)))))) _ before result True.intro called
  | .inl (.inr (.inr key)) => fun before result _ called =>
      keep_model_map (.inr (.inl (.inl (.inr (.inr key))))) _ before result True.intro called
  | .inr (.inl request) => fun before result _ called => keep_model_query (.inr (.inl (.inr (request, .literal candidate)))) before result True.intro called
  | .inr (.inr query) => fun before result _ called => keep_model_query (.inr (.inr query)) before result True.intro called

private theorem source_program_sessions {Value : Type} (work : OracleComp LiteralSpec Value)
    (before : ModelState) (result : Value × ModelState) :
    work.AllQueriesSatisfy (SourceQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) →
    result ∈ support ((simulateQ sourceInterpreter work).run before) →
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    intro _quiet called
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    exact congrArg (fun result : Value × ModelState => result.2.1.1.1.server.sessions) called
  | query_bind query next ih =>
    intro quiet called
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    exact (ih reply middle result (quiet.2 reply) rest).trans
      (source_query_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before (reply, middle) quiet.1 first)



omit primitives in
private theorem trusted_source_noPut {Value : Type}
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E)) work).AllQueriesSatisfy
      (SourceQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  apply source_noPut_simulate
  rintro (world | (other | (pool | key)))
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
    QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceQuiet]

private theorem source_beacon_sessions {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ sourceInterpreter
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemBeaconCompiler.beacon work)))).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := called
  have bodyCount : body.2.1.1.1.server.sessions = opening.2.1.1.1.server.sessions :=
    source_program_sessions setup checks wire route representation created credential view failure allocation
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
  exact (congrArg (fun value : Value × ModelState => value.2.1.1.1.server.sessions) ended).trans
    (bodyCount.trans (source_query_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (.inl (.inl (.inl .get))) before opening True.intro got))

attribute [local irreducible] RegistrationNativeKemBeaconCompiler.beacon RegistrationNativeBeaconFrontend.create

/-- The actual complete typed constructor keeps the Server session roster, including all failed native construction and storage branches, under arbitrary private roots. -/
theorem create_sessions (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : ModelState) (result : RustM (Option Nat) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire (.inr (.create edPin mlPin keyId)))).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions :=
  source_beacon_sessions setup checks wire route representation created credential view failure allocation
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
      (SourceQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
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
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceQuiet]

omit primitives in
private theorem bundle_body_noPut {Value : Type}
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source)) work)).AllQueriesSatisfy
      (SourceQuiet (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  simpa only [QueryImpl.simulateQ_compose] using
    (source_noPut_simulate
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.embed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler)
      (bundle_query_noPut (n := n) (source := source) (E := E) (KemSK := KemSK)) work)

private theorem source_bundle_sessions (index : Nat) (before : ModelState)
    (result : RustM (Option Pqxdh.Bytes) × ModelState)
    (called : result ∈ support ((simulateQ sourceInterpreter
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup index))).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := called
  have bodyCount : body.2.1.1.1.server.sessions = opening.2.1.1.1.server.sessions :=
    source_program_sessions setup checks wire route representation created credential view failure allocation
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
  exact (congrArg (fun value : RustM (Option Pqxdh.Bytes) × ModelState => value.2.1.1.1.server.sessions) ended).trans
    (bodyCount.trans (source_query_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (.inl (.inl (.inl .get))) before opening True.intro got))

attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemBundle.program

/-- The actual complete typed Bundle callback keeps the Server session roster through its trusted/writer body and current-state commit, including every failed publication. -/
theorem bundle_sessions (index : Nat) (before : ModelState) (result : RustM (Option Pqxdh.Bytes) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire (.inr (.bundle index)))).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions :=
  source_bundle_sessions setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed index before result
    ((congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Pqxdh.Bytes)) => result ∈ support (execution.run before))
      (literal_program_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire (.inr (.bundle index)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire (.inr (.bundle index)) True.intro))).mp called)


#guard_full_output_values create_sessions includes [literal_program_source, source_beacon_sessions]
#guard_full_output_values bundle_sessions includes [literal_program_source, source_bundle_sessions]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle.create_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle.create_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle.bundle_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle.bundle_sessions

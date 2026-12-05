-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRosterFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleMetadata
import BeaconcryptCore.Computational.RegistrationNativeKemBirthOwners
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativeKemBeaconFootprint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
/-! Roster/pool alignment on the live Word layer, part 2: every typed callback and every indexed live callback of the root-model Word service keeps the alignment.

`RootAligned pairs state` is the alignment `RosterAligned` of the private pool rows with the Beacon owner roster of one root-model state. For an arbitrary root interpreter and cache (the live game uses the witness root pair), `typed_aligned` shows that every typed callback keeps it:

- single-query callbacks (coins, Build, HMAC, hash, Server and Beacon records) issue one query that neither installs a native client nor creates a pool row (`Plain`);
- the typed Accept changes the native client only through `modify` updates of the parsed counter and the Server request journal (`typedAccept_frames`, following the structure of the parsed-counter proof `ServerWordAcceptCounter`);
- Finish and Bundle create no pool row (`LiveFsClientResourceWordCreatesBeacon.finish_zero`, `LiveFsClientResourceWordCreates.literal_bound`) and commit the owner list produced by their body, whose KEM public keys are those of the opening roster (`finish_keeps`, `RegistrationNativePlatformBundleMetadata.program`);
- the Beacon constructor (`create_aligned`) either fails before the private KEM birth, keeping both lists (`RegistrationNativeKemBirthOwners.prepare_owners`, `RegistrationNativeKemBeaconFootprint.prepare_zero`), or appends exactly one owner whose stored KEM public key is the public half of the one appended pool row (`RegistrationNativeBeaconBirth.append_supported`, `root_model_create`); that row is the prepared pair at the old row count whenever the prepared family has one there. This is the check that no reachable run consumes a prepared pair without a roster entry at the same index.

`typed_program_aligned` lifts this to adaptive typed programs and `indexed_aligned` to every indexed live callback (low callbacks through the raw adapter, Get, post-processing and pool reveals). The literal source interpretation `literalService` and its equation `literal_program_source` are restated privately from `LiveFsCellKernelWordModelBeaconCreateBundle`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open BeaconcryptCore.Refinement
open PqxdhKemIndCca

section Typed
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)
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

omit primitives in
private theorem output_support {J σ V : Type} {spec : OracleSpec J} (impl : QueryImpl spec (StateT σ ProbComp))
    (work : OracleComp spec V) (state : σ) (result : V × σ) (called : result ∈ support ((simulateQ impl work).run state)) :
    result.1 ∈ support work :=
  support_simulateQ_run'_subset impl work state (by rw [StateT.run'_eq, support_map]; exact ⟨result, called, rfl⟩)

/-- Roster/pool alignment of one root-model state. -/
def RootAligned (pairs : List (MlKem768PublicKey × KemSK)) (state : WordState × Cache) : Prop :=
  RosterAligned pairs state.1.2.1.1.keys state.1.1.1.beacons

/-- Word queries that neither install a native client nor create a private pool row. -/
private def Plain : (WordSpec).Domain → Prop
  | .inl (.inl (.put _)) => False
  | .inr (.inl (.inl (.inr (.inl .create)))) => False
  | _ => True

/-- A Word program keeps the Beacon roster and the private pool rows on every supported outcome. -/
private def Frames {Value : Type} (work : OracleComp WordSpec Value) : Prop :=
  ∀ (before : ModelState) (result : Value × ModelState), result ∈ support ((simulateQ modelService work).run before) →
    result.2.1.1.1.beacons = before.1.1.1.beacons ∧ result.2.1.2.1.1.keys = before.1.2.1.1.keys

local notation "Framed" => Frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem plain_query (query : (WordSpec).Domain) (plain : Plain query) : Framed (liftM ((WordSpec).query query)) := by
  intro before result called
  simp only [simulateQ_spec_query] at called
  refine ⟨?_, root_model_keys setup nativeAmbient selected pairs publicKey challenge candidate root exposed query ?_ before result called⟩
  · rw [root_model_beacons setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed query before result called]
    rcases query with (nativeQuery | currentQuery) | kernel
    · cases nativeQuery
      all_goals first | rfl | exact False.elim plain
    · rfl
    · rfl
  · intro creates
    rw [RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.creates_iff] at creates
    subst creates
    exact plain

private theorem pure_frames {Value : Type} (value : Value) : Framed (pure value) := by
  intro before result called
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
  subst called
  exact ⟨rfl, rfl⟩

private theorem bind_frames {A B : Type} (work : OracleComp WordSpec A) (next : A → OracleComp WordSpec B)
    (first : Framed work) (later : ∀ value, Framed (next value)) : Framed (work >>= next) := by
  intro before result called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨middle, started, continued⟩ := called
  obtain ⟨b1, k1⟩ := first before middle started
  obtain ⟨b2, k2⟩ := later middle.1 middle.2 result continued
  exact ⟨b2.trans b1, k2.trans k1⟩

local notation "frames_pure" => pure_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "frames_bind" => bind_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "frames_plain" => plain_query (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem quiet_frames {Value : Type} (work : OracleComp WordSpec Value)
    (quiet : work.AllQueriesSatisfy (Plain (n := n) (source := source) (E := E) (KemSK := KemSK))) : Framed work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact frames_pure value
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    exact frames_bind _ _ (frames_plain query quiet.1) (fun reply => ih reply (quiet.2 reply))

local notation "frames_quiet" => quiet_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem modify_frames (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source)
    (law : ∀ state, (change state).beacons = state.beacons) :
    Framed (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify change) := by
  intro before result called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify setup checks wire route representation created
    credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge
    candidate root exposed change before, mem_support_pure_iff] at called
  subst called
  exact ⟨law _, rfl⟩

omit primitives in
private theorem agreement_core_plain (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore
      (n := n) (source := source) (E := E) (KemSK := KemSK) checks query).AllQueriesSatisfy
      (Plain (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  rcases query with ⟨request, word⟩
  cases request
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
    simulateQ_spec_query, simulateQ_pure, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    allQueriesSatisfy_query_iff, allQueriesSatisfy_pure, Plain]
  case encapsulate key =>
    cases key
    all_goals dsimp only
    all_goals first | exact allQueriesSatisfy_pure _ _ | split
    all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
      simulateQ_map, simulateQ_pure,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      allQueriesSatisfy_def, isQueryBound_map_iff, isQueryBound_query_iff, Plain]

local notation "frames_modify" => modify_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem agreement_frames {Value : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value) :
    Framed (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact frames_pure value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact frames_bind _ _ (frames_bind _ _ (frames_modify _ (fun _ => rfl))
      (fun _ => frames_quiet _ (agreement_core_plain checks query))) ih

local notation "frames_agreement" => agreement_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
private theorem get_frames : Framed RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get :=
  frames_plain (.inl (.inl .get)) trivial

private theorem current_frames (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Framed (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current query) :=
  frames_plain (.inl (.inr query)) trivial

local notation "frames_get" => get_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "frames_current" => current_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem begin_frames (authenticated : registration.AuthenticatedInit) :
    Framed (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.begin
  refine frames_bind _ _ frames_get ?_
  intro started
  split
  · exact frames_pure _
  · exact frames_agreement _

omit primitives in
private theorem finishWord_plain (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord
      (n := n) (source := source) (E := E) (KemSK := KemSK) result).AllQueriesSatisfy
      (Plain (n := n) (source := source) (E := E) (KemSK := KemSK)) := by
  cases result <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
    allQueriesSatisfy_pure]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finish]
  split <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, Plain]

local notation "frames_begin" => begin_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem afterAuthentication_frames (authenticated : registration.AuthenticatedInit) :
    Framed (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication
  refine frames_bind _ _ frames_get ?_
  intro before
  split
  · exact frames_pure _
  · exact frames_bind _ _ (frames_current .reserve) (fun admitted => match admitted with
      | false => frames_pure _
      | true => frames_bind _ _ (frames_begin authenticated)
        (fun result => frames_quiet _ (finishWord_plain result)))

local notation "frames_afterAuthentication" => afterAuthentication_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem afterPin_frames (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Framed (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin) :=
  match pin with
  | .fail _ => frames_pure _
  | .div => frames_pure _
  | .ok .None => frames_pure _
  | .ok (.Some pin) => frames_bind _ _ (frames_current (.authenticate pin packet))
      (fun checked => match checked with
      | .fail _ => frames_pure _
      | .div => frames_pure _
      | .ok (_, .Accepted authenticated) => frames_afterAuthentication authenticated
      | .ok (_, .HashRequested _) => frames_pure _
      | .ok (_, .Ed25519VerificationRequested _) => frames_pure _
      | .ok (_, .Rejected) => frames_pure _)

private theorem accept_frames (packet : registration.InitPacket) :
    Framed (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet) :=
  frames_bind _ _ (frames_current .pin)
    (afterPin_frames setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet)

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain

/-- The typed Accept keeps the Beacon roster and private pool rows on every outcome. -/
private theorem typedAccept_frames (packet : registration.InitPacket) :
    Framed (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) :=
  frames_bind _ _ (frames_modify _ (fun _ => rfl)) (fun _ => accept_frames setup checks wire route representation created credential view
    failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet)

/-- Programs without private pool creation keep the private pool rows. -/
private theorem program_keys {Value : Type} (work : OracleComp WordSpec Value) (bounded : work.IsQueryBoundP (Creates (KemSK := KemSK)) 0)
    (before : ModelState) (result : Value × ModelState) (called : result ∈ support ((simulateQ modelService work).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    subst called
    rfl
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, first, rest⟩ := called
    have quiet : ¬Creates query := by
      rcases bounded.1 with absent | impossible
      · exact absent
      · exact absurd impossible (Nat.lt_irrefl 0)
    exact (ih middle.1 (by simpa only [quiet, ite_false] using bounded.2 middle.1) middle.2 result rest).trans
      (root_model_keys setup nativeAmbient selected pairs publicKey challenge candidate root exposed query quiet before middle first)

private theorem commit_beacons {Value : Type} (body : (Value × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
        (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before)) :
    result.2.1.1.1.beacons = body.1.2 ∧ result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at called
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before, pure_bind] at called
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_put setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed,
    pure_bind, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
  subst called
  exact ⟨rfl, rfl⟩

local notation "frames_keys" => program_keys (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "frames_commit" => commit_beacons (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

private theorem frames_aligned {Value : Type} (work : OracleComp WordSpec Value) (framed : Framed work) (before : ModelState)
    (result : Value × ModelState) (prior : RootAligned pairs before) (called : result ∈ support ((simulateQ modelService work).run before)) :
    RootAligned pairs result.2 := by
  obtain ⟨beacons, keys⟩ := framed before result called
  change RosterAligned pairs result.2.1.2.1.1.keys result.2.1.1.1.beacons
  rw [beacons, keys]
  exact prior

/-- Complete Beacon Finish keeps the roster alignment: it creates no pool row and its commit installs owners with the opening KEM public keys. -/
theorem finish_aligned (finishWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : ModelState) (result : RustM (Option Pqxdh.Bytes) × ModelState) (prior : RootAligned pairs before)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup finishWire index packet)).run before)) :
    RootAligned pairs result.2 := by
  have keys := frames_keys _ (RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_zero setup finishWire index packet)
    before result called
  change result ∈ support ((simulateQ modelService (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup finishWire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before) at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, simulateQ_spec_query] at called
  obtain ⟨opening, got, ⟨body, finished, committed⟩⟩ := called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created
    credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge
    candidate root exposed before, mem_support_pure_iff] at got
  subst got
  have kept := finish_keeps setup finishWire index packet _ _ body.1 (output_support _ _ _ body finished)
  obtain ⟨installed, _⟩ := frames_commit body.1 body.2 result committed
  unfold RootAligned
  rw [keys]
  apply aligned_same pairs _ before.1.1.1.beacons _ prior
  rw [installed, kept]
  rfl

local notation "LiteralSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Literal" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)
local notation "compileLiteral" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile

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


local notation "literal_source" => literal_program_source (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "model_get" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created
  credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge
  candidate root exposed
local notation "model_put" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_put setup checks wire route representation created
  credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge
  candidate root exposed

/-- The literal Bundle callback keeps the roster alignment: no pool row is created and the committed owners keep their KEM public keys. -/
theorem bundle_aligned (typedWire : RegistrationNativeWire.Wire) (index : Nat) (before : ModelState)
    (result : RustM (Option Pqxdh.Bytes) × ModelState) (prior : RootAligned pairs before)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire (.inr (.bundle index)))).run before)) :
    RootAligned pairs result.2 := by
  have bound : (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks typedWire
      (.inr (.bundle index))).IsQueryBoundP (Creates (KemSK := KemSK)) 0 :=
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.literal_bound _ _ 0 (by
      simpa [RegistrationNativeRawAdapter.kind] using (RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.typed_step
        (n := n) (source := source) (E := E) setup checks typedWire .create (.inr (.bundle index))))
  have keys := frames_keys _ bound before result called
  have source := (congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Pqxdh.Bytes)) => result ∈ support (execution.run before))
      (literal_source (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks typedWire (.inr (.bundle index)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks typedWire (.inr (.bundle index)) True.intro))).mp called
  change result ∈ support ((simulateQ sourceInterpreter
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup index))).run before) at source
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at source
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := source
  simp only [literalService] at got readCurrent committed
  rw [model_get before, mem_support_pure_iff] at got
  subst got
  rw [model_get body.2, mem_support_pure_iff] at readCurrent
  subst readCurrent
  rw [model_put, mem_support_pure_iff] at committed
  subst committed
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  subst ended
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] at ran
  have reached := output_support _ _ _ body ran
  unfold RootAligned
  rw [keys]
  apply aligned_same pairs _ before.1.1.1.beacons _ prior
  have same := congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemPublic)
    (RegistrationNativePlatformBundleMetadata.program setup source index _ _ body.1 reached)
  simpa only [List.map_map, Function.comp_def, RegistrationNativeOwnerFields.metadata, RegistrationNativeKemServerState.mask] using same

local notation "trustedImpl" => (((sourceInterpreter ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed) ∘ₛ
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.old) ∘ₛ RegistrationNativeKemBeaconCompiler.trusted (mlSource := source))
local notation "counted" => RegistrationNativeKemBeaconFootprint.counted (n := n) (KemSK := KemSK) RegistrationNativeKemBeaconFootprint.Kind.create

private theorem mapped_keys {Value : Type} (query : (WordSpec).Domain) (quiet : ¬Creates query)
    (observe : (WordSpec).Range query → Value) (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((observe <$> modelService query).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  rw [StateT.run_map, support_map] at called
  obtain ⟨actual, reached, rfl⟩ := called
  exact root_model_keys setup nativeAmbient selected pairs publicKey challenge candidate root exposed query quiet before actual reached

private theorem trusted_keys (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (quiet : ¬counted query)
    (before : ModelState) (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × ModelState)
    (called : result ∈ support ((trustedImpl query).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  rcases query with world | (other | (pool | key))
  · simp only [QueryImpl.apply_compose, RegistrationNativeKemBeaconCompiler.trusted, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      literalService] at called
    exact root_model_keys setup nativeAmbient selected pairs publicKey challenge candidate root exposed (.inl (.inl (.world world)))
      (by simp [Creates]) before result called
  · simp only [QueryImpl.apply_compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, literalService] at called
    exact root_model_keys setup nativeAmbient selected pairs publicKey challenge candidate root exposed (.inl (.inl (.primitive other)))
      (by simp [Creates]) before result called
  · cases pool with
    | create => exact False.elim (quiet rfl)
    | reveal handle =>
      simp only [QueryImpl.apply_compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, literalService] at called
      exact root_model_keys setup nativeAmbient selected pairs publicKey challenge candidate root exposed
        (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) (by simp [Creates]) before result called
    | decapsulate handle ciphertext =>
      simp only [QueryImpl.apply_compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, literalService] at called
      exact mapped_keys setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inr (.inl (.inl (.inr (.inl (.decapsulate handle ciphertext)))))) (by simp [Creates]) _ before result called
  · simp only [QueryImpl.apply_compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, literalService] at called
    exact mapped_keys setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (.inr (.inl (.inl (.inr (.inr key))))) (by simp [Creates]) _ before result called

private theorem trusted_program_keys {Value : Type} (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (bounded : work.IsQueryBoundP counted 0) (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ trustedImpl work).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    subst called
    rfl
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, first, rest⟩ := called
    have quiet : ¬counted query := by
      rcases bounded.1 with absent | impossible
      · exact absent
      · exact absurd impossible (Nat.lt_irrefl 0)
    exact (ih middle.1 (by simpa only [quiet, ite_false] using bounded.2 middle.1) middle.2 result rest).trans
      (trusted_keys setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query quiet before middle first)

private theorem trusted_create (before : ModelState) (result : (Nat × MlKem768PublicKey) × ModelState)
    (called : result ∈ support ((trustedImpl (.inr (.inr (.inl .create)))).run before)) :
    ∃ pair, result.1 = (before.1.2.1.1.keys.length, pair.1) ∧ result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ [pair] ∧
      ∀ prepared, pairs[before.1.2.1.1.keys.length]? = some prepared → pair = prepared := by
  simp only [QueryImpl.apply_compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, literalService] at called
  obtain ⟨pair, reply, keys, reserved, _⟩ := root_model_create setup nativeAmbient selected pairs publicKey challenge candidate root exposed
    before result called
  exact ⟨pair, reply, keys, reserved⟩

private theorem source_beacon {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ sourceInterpreter
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
          (RegistrationNativeKemBeaconCompiler.beacon work)))).run before)) :
    ∃ body, body ∈ support ((simulateQ trustedImpl ((work.run before.1.1.1.beacons).run
        (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world))).run
        (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)) ∧
      result.2.1.1.1.beacons = body.1.1.2 ∧ result.2.1.2.1.1.keys = body.2.1.2.1.1.keys := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := called
  simp only [literalService] at got readCurrent committed
  rw [model_get before, mem_support_pure_iff] at got
  subst got
  rw [model_get body.2, mem_support_pure_iff] at readCurrent
  subst readCurrent
  rw [model_put, mem_support_pure_iff] at committed
  subst committed
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  subst ended
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] at ran
  exact ⟨body, ran, rfl, rfl⟩

attribute [local irreducible] RegistrationNativeKemBeaconCompiler.beacon RegistrationNativeBeaconFrontend.create
  RegistrationNativeBeaconFrontend.prepare

/-- The literal Beacon constructor keeps the roster alignment: it fails before the private KEM birth, or appends exactly one owner whose public key is the one appended pool row. -/
theorem create_aligned (typedWire : RegistrationNativeWire.Wire) (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : ModelState) (result : RustM (Option Nat) × ModelState) (prior : RootAligned pairs before)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire (.inr (.create edPin mlPin keyId)))).run before)) :
    RootAligned pairs result.2 := by
  obtain ⟨body, ran, finalBeacons, finalKeys⟩ := source_beacon setup checks wire route representation created credential view failure
    allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId) before result
    ((congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Nat)) => result ∈ support (execution.run before))
      (literal_source (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks typedWire (.inr (.create edPin mlPin keyId)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks typedWire (.inr (.create edPin mlPin keyId)) True.intro))).mp called)
  unfold RootAligned
  rw [finalBeacons, finalKeys]
  rw [RegistrationNativeBeaconBirth.create_program, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at ran
  obtain ⟨prepared, reached, continued⟩ := ran
  have prepKeys := trusted_program_keys setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed _
    (RegistrationNativeKemBeaconFootprint.prepare_zero .create edPin mlPin keyId _ _) _ prepared reached
  have prepOwners := RegistrationNativeKemBirthOwners.prepare_owners edPin mlPin keyId _ _ prepared.1 (output_support _ _ _ prepared reached)
  cases outcome : prepared.1.1.1 with
  | fail error | div =>
      simp only [outcome, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
      subst continued
      rw [prepKeys, prepOwners]
      exact prior
  | ok reply => cases reply with
    | none =>
        simp only [outcome, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
        subst continued
        rw [prepKeys, prepOwners]
        exact prior
    | some ready =>
        simp only [outcome] at continued
        obtain ⟨born, middle, worldOwner, after, generated, allocated, terminal⟩ :=
          RegistrationNativeBeaconBirth.append_supported setup source trustedImpl edPin keyId
            ready.pin ready.identity ready.prekey prepared.1.1.2 prepared.1.2 prepared.2 _ continued
        obtain ⟨pair, reply, appended, reserved⟩ := trusted_create setup checks wire route representation created credential view failure
          allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
          prepared.2 (born, middle) generated
        have allocatedKeys := trusted_keys setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
          _ (by simp [RegistrationNativeKemBeaconFootprint.counted]) middle (worldOwner, after) allocated
        subst terminal
        change RosterAligned pairs after.1.2.1.1.keys (prepared.1.1.2 ++ _)
        rw [allocatedKeys, appended]
        rw [prepKeys] at reserved ⊢
        apply aligned_append pairs _ pair before.1.1.1.beacons _ prior reserved
        rw [prepOwners, List.map_append, List.map_singleton]
        congr 2
        exact congrArg (fun value : Nat × MlKem768PublicKey => value.2) reply

private theorem map_frames {A B : Type} (observe : A → B) (work : OracleComp WordSpec A) (framed : Framed work) :
    Framed (observe <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact frames_bind _ _ framed (fun _ => frames_pure _)

local notation "frames_map" => map_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "aligned_frames" => frames_aligned (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

attribute [local irreducible] RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformPublicAdapterArchivalKemBundle.program

/-- Every typed callback of the root-model Word service keeps the roster/pool alignment, for arbitrary root replies and caches. -/
theorem typed_aligned (typedWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : ModelState)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ModelState) (prior : RootAligned pairs before)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire query)).run before)) :
    RootAligned pairs result.2 := by
  cases query with
  | inl coin =>
    change result ∈ support ((simulateQ modelService
      (liftM ((WordSpec).query (.inl (.inl (.world (.inl coin))))))).run before) at called
    exact aligned_frames _ (frames_plain (.inl (.inl (.world (.inl coin)))) trivial) before result prior called
  | inr command =>
    cases command with
    | build handle application =>
      let observe : RustM (Option (U64 × alloc.vec.Vec U8)) → RustM (Option (U64 × Pqxdh.Bytes)) := fun value => do
        let optional ← value
        .ok (optional.map fun entry => (entry.1, TranscriptAuthParts.absSlice entry.2))
      change result ∈ support ((simulateQ modelService
        (observe <$> (liftM ((WordSpec).query (.inl (.inr (.build handle application))))))).run before) at called
      exact aligned_frames _ (frames_map observe _ (frames_plain (.inl (.inr (.build handle application))) trivial)) before result prior called
    | create edPin mlPin keyId =>
      exact create_aligned setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire edPin mlPin keyId before result prior called
    | bundle index =>
      exact bundle_aligned setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire index before result prior called
    | accept packet =>
      exact aligned_frames _ (typedAccept_frames setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet)
        before result prior called
    | finish index packet =>
      exact finish_aligned setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire typedWire) index packet before result prior called
    | hmac key message =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inr (.inr (key, message)))))).run before) at called
      exact aligned_frames _ (frames_plain (.inr (.inr (key, message))) trivial) before result prior called
    | hash bytes =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inl (.world (.inr (.hash bytes)))))))).run before) at called
      exact aligned_frames _ (frames_plain (.inl (.inl (.world (.inr (.hash bytes))))) trivial) before result prior called
    | serverSend key plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inl (plaintext, key))))))))).run before) at called
      exact aligned_frames _ (frames_plain (.inl (.inr (.record (.inl (.inl (plaintext, key)))))) trivial) before result prior called
    | serverRaw raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inr raw)))))))).run before) at called
      exact aligned_frames _ (frames_plain (.inl (.inr (.record (.inl (.inr raw))))) trivial) before result prior called
    | beaconSend owner plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inl plaintext)))))))).run before) at called
      exact aligned_frames _ (frames_plain (.inl (.inr (.record (.inr (owner, .inl plaintext))))) trivial) before result prior called
    | beaconRaw owner raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inr raw)))))))).run before) at called
      exact aligned_frames _ (frames_plain (.inl (.inr (.record (.inr (owner, .inr raw))))) trivial) before result prior called

/-- Arbitrary adaptive typed programs keep the roster/pool alignment. -/
theorem typed_program_aligned {Value : Type} (typedWire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : ModelState)
    (result : Value × ModelState) (prior : RootAligned pairs before)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire) work)).run before)) :
    RootAligned pairs result.2 := by
  rw [← QueryImpl.simulateQ_compose] at called
  exact OracleComp.simulateQ_run_preserves_inv_of_query _ (RootAligned pairs)
    (fun query current held next reached => typed_aligned setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      typedWire query current next held (by simpa only [QueryImpl.apply_compose] using reached))
    work before prior result called

private theorem plain_step (query : (WordSpec).Domain) (plain : Plain query) (before : ModelState)
    (result : (WordSpec).Range query × ModelState) (prior : RootAligned pairs before)
    (called : result ∈ support ((modelService query).run before)) : RootAligned pairs result.2 :=
  aligned_frames _ (frames_plain query plain) before result prior (by simpa only [simulateQ_spec_query] using called)

local notation "step_plain" => plain_step (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

omit primitives in
private theorem post_literal (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := source) (E := E) setup query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  | inr query =>
    cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]

private theorem post_aligned (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) (before : ModelState)
    (result : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Range query × ModelState) (prior : RootAligned pairs before)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordClient.word setup checks (.inr (.inr query)))).run before)) :
    RootAligned pairs result.2 := by
  have source := (congrArg (fun execution : StateT ModelState ProbComp _ => result ∈ support (execution.run before))
      (literal_source (RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup query) (post_literal setup query))).mp called
  cases query with
  | inl coin =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, literalService] at source
    exact step_plain (.inl (.inl (.world (.inl coin)))) trivial before result prior source
  | inr request =>
    cases request with
    | hmac key message =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootClient.post, simulateQ_spec_query, literalService] at source
      exact step_plain (.inr (.inr (key, message))) trivial before result prior source
    | hash bytes =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
        RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, literalService] at source
      exact step_plain (.inl (.inl (.world (.inr (.hash bytes))))) trivial before result prior source

/-- Every indexed live callback (low callback through the raw adapter, Get, post-processing and pool reveal) of the root-model Word service keeps the roster/pool alignment, for arbitrary root replies and caches. -/
theorem indexed_aligned (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Range query × ModelState)
    (prior : RootAligned pairs before)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (E := E) setup checks query)).run before)) :
    RootAligned pairs result.2 := by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle)
  · change result ∈ support ((simulateQ modelService ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low)).run [])).run before) at called
    have forgot : (result.1.1, result.2) ∈ support ((simulateQ modelService
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks low)).run before) := by
      rw [← RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks low) [],
        simulateQ_map, StateT.run_map, support_map]
      exact ⟨result, called, rfl⟩
    exact typed_program_aligned setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      RegistrationNativeConcreteCodec.wire _ before (result.1.1, result.2) prior forgot
  · exact step_plain (.inl (.inl .get)) trivial before result prior (by simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      simulateQ_spec_query] using called)
  · exact post_aligned setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      post before result prior called
  · exact step_plain (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) trivial before result prior
      (by simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord, simulateQ_spec_query] using called)

end Typed

#guard_full_output_values create_aligned includes [RegistrationNativeBeaconBirth.append_supported,
  RegistrationNativeKemBirthOwners.prepare_owners, RegistrationNativeKemBeaconFootprint.prepare_zero, root_model_create, aligned_append]
#guard_full_output_values finish_aligned includes [finish_keeps,
  RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_zero]
#guard_full_output_values bundle_aligned includes [RegistrationNativePlatformBundleMetadata.program,
  RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.literal_bound]
#guard_full_output_values typed_aligned includes [create_aligned, bundle_aligned, finish_aligned, root_model_beacons, root_model_keys]
#guard_full_output_values indexed_aligned includes [typed_program_aligned,
  RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RootAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RootAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.finish_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.finish_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.bundle_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.bundle_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.create_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.create_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.typed_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.typed_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.typed_program_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.typed_program_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.indexed_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.indexed_aligned

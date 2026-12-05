-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsLiteral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsFinishTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Every complete typed callback preserves an already consumed Beacon owner, including source constructor, writer, Finish and all record branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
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


variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => WordState × Cache
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup nativeAmbient selected pairs publicKey challenge candidate root exposed
local notation "modelGet" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "modelPut" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_put setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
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

private theorem map_frames {A B : Type} (observe : A → B) (work : OracleComp WordSpec A) (framed : Framed work) :
    Framed (observe <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact frames_bind _ _ framed (fun _ => frames_pure _)

local notation "frames_map" => map_frames (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
private theorem framed_done {Value : Type} (work : OracleComp WordSpec Value) (framed : Framed work)
    (before : ModelState) (result : Value × ModelState) {index : Nat} (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((simulateQ modelService work).run before)) : NativeDone index result.2.1.1.1.beacons := by
  rw [(framed before result called).1]
  exact prior

local notation "done_frames" => framed_done (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

attribute [local irreducible] RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformPublicAdapterArchivalKemBundle.program
  RegistrationNativeKemBeaconCompiler.beacon RegistrationNativeBeaconFrontend.create RegistrationNativeBeaconFrontend.prepare

theorem typed_done (index : Nat) (typedWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : ModelState)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ModelState) (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire query)).run before)) :
    NativeDone index result.2.1.1.1.beacons := by
  cases query with
  | inl coin =>
    change result ∈ support ((simulateQ modelService
      (liftM ((WordSpec).query (.inl (.inl (.world (.inl coin))))))).run before) at called
    exact done_frames _ (frames_plain (.inl (.inl (.world (.inl coin)))) trivial) before result prior called
  | inr command =>
    cases command with
    | build handle application =>
      let observe : RustM (Option (U64 × alloc.vec.Vec U8)) → RustM (Option (U64 × Pqxdh.Bytes)) := fun value => do
        let optional ← value
        .ok (optional.map fun entry => (entry.1, TranscriptAuthParts.absSlice entry.2))
      change result ∈ support ((simulateQ modelService
        (observe <$> (liftM ((WordSpec).query (.inl (.inr (.build handle application))))))).run before) at called
      exact done_frames _ (frames_map observe _ (frames_plain (.inl (.inr (.build handle application))) trivial)) before result prior called
    | create edPin mlPin keyId =>
      exact typed_create_done setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire index edPin mlPin keyId before result prior called
    | bundle target =>
      exact typed_bundle_done setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire index target before result prior called
    | accept packet =>
      exact done_frames _ (typedAccept_frames setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet)
        before result prior called
    | finish target packet =>
      exact typed_finish_done setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire typedWire) index target packet result.1 before result.2 prior called
    | hmac key message =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inr (.inr (key, message)))))).run before) at called
      exact done_frames _ (frames_plain (.inr (.inr (key, message))) trivial) before result prior called
    | hash bytes =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inl (.world (.inr (.hash bytes)))))))).run before) at called
      exact done_frames _ (frames_plain (.inl (.inl (.world (.inr (.hash bytes))))) trivial) before result prior called
    | serverSend key plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inl (plaintext, key))))))))).run before) at called
      exact done_frames _ (frames_plain (.inl (.inr (.record (.inl (.inl (plaintext, key)))))) trivial) before result prior called
    | serverRaw raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inr raw)))))))).run before) at called
      exact done_frames _ (frames_plain (.inl (.inr (.record (.inl (.inr raw))))) trivial) before result prior called
    | beaconSend owner plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inl plaintext)))))))).run before) at called
      exact done_frames _ (frames_plain (.inl (.inr (.record (.inr (owner, .inl plaintext))))) trivial) before result prior called
    | beaconRaw owner raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inr raw)))))))).run before) at called
      exact done_frames _ (frames_plain (.inl (.inr (.record (.inr (owner, .inr raw))))) trivial) before result prior called


theorem typed_program_done {Value : Type} (index : Nat) (typedWire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : ModelState)
    (result : Value × ModelState) (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire) work)).run before)) :
    NativeDone index result.2.1.1.1.beacons := by
  rw [← QueryImpl.simulateQ_compose] at called
  exact OracleComp.simulateQ_run_preserves_inv_of_query _ (fun state : ModelState => NativeDone index state.1.1.1.beacons)
    (fun query current held next reached => typed_done setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      index typedWire query current next held (by simpa only [QueryImpl.apply_compose] using reached))
    work before prior result called

theorem query_terminal_frame (query : (WordSpec).Domain)
    (notPut : ∀ next, query ≠ .inl (.inl (.put next)))
    (notCreate : query ≠ .inr (.inl (.inl (.inr (.inl .create)))))
    (before : ModelState) (result : (WordSpec).Range query × ModelState) {index : Nat}
    (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((modelService query).run before)) : NativeDone index result.2.1.1.1.beacons := by
  have plain : Plain query := by
    unfold Plain
    split
    · exact False.elim (notPut _ rfl)
    · exact False.elim (notCreate rfl)
    · trivial
  exact done_frames _ (frames_plain query plain) before result prior (by simpa only [simulateQ_spec_query] using called)
private theorem beacons_only {Value : Type} (work : OracleComp WordSpec Value) (framed : Framed work)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService work).run before)) : result.2.1.1.1.beacons = before.1.1.1.beacons :=
  (framed before result called).1
local notation "beacons_frames" => beacons_only (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

theorem typed_other_frame (typedWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : ModelState)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ModelState) (outside : match query with | .inr (.create _ _ _) | .inr (.bundle _) | .inr (.finish _ _) => False | _ => True)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire query)).run before)) :
    result.2.1.1.1.beacons = before.1.1.1.beacons := by
  cases query with
  | inl coin =>
    change result ∈ support ((simulateQ modelService
      (liftM ((WordSpec).query (.inl (.inl (.world (.inl coin))))))).run before) at called
    exact beacons_frames _ (frames_plain (.inl (.inl (.world (.inl coin)))) trivial) before result called
  | inr command =>
    cases command with
    | build handle application =>
      let observe : RustM (Option (U64 × alloc.vec.Vec U8)) → RustM (Option (U64 × Pqxdh.Bytes)) := fun value => do
        let optional ← value
        .ok (optional.map fun entry => (entry.1, TranscriptAuthParts.absSlice entry.2))
      change result ∈ support ((simulateQ modelService
        (observe <$> (liftM ((WordSpec).query (.inl (.inr (.build handle application))))))).run before) at called
      exact beacons_frames _ (frames_map observe _ (frames_plain (.inl (.inr (.build handle application))) trivial)) before result called
    | create _ _ _ | bundle _ => exact False.elim outside
    | accept packet =>
      exact beacons_frames _ (typedAccept_frames setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet)
        before result called
    | finish _ _ => exact False.elim outside
    | hmac key message =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inr (.inr (key, message)))))).run before) at called
      exact beacons_frames _ (frames_plain (.inr (.inr (key, message))) trivial) before result called
    | hash bytes =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inl (.world (.inr (.hash bytes)))))))).run before) at called
      exact beacons_frames _ (frames_plain (.inl (.inl (.world (.inr (.hash bytes))))) trivial) before result called
    | serverSend key plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inl (plaintext, key))))))))).run before) at called
      exact beacons_frames _ (frames_plain (.inl (.inr (.record (.inl (.inl (plaintext, key)))))) trivial) before result called
    | serverRaw raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inr raw)))))))).run before) at called
      exact beacons_frames _ (frames_plain (.inl (.inr (.record (.inl (.inr raw))))) trivial) before result called
    | beaconSend owner plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inl plaintext)))))))).run before) at called
      exact beacons_frames _ (frames_plain (.inl (.inr (.record (.inr (owner, .inl plaintext))))) trivial) before result called
    | beaconRaw owner raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inr raw)))))))).run before) at called
      exact beacons_frames _ (frames_plain (.inl (.inr (.record (.inr (owner, .inr raw))))) trivial) before result called


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_program_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_program_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.query_terminal_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.query_terminal_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_other_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_other_frame

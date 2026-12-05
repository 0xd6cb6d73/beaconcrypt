-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource

/-! The complete marked frontend program with the private challenge-slot tracker kept, mapped to one slot-free tracked native run. A tracked native typed handler is defined: the typed Build is the tracked native frontend Build (whose eager material demand records its masked reply while a challenge callback is marked active), every other typed callback is the untracked native callback of the warm source chain with the tracker unchanged, and a private marker only sets the activity flag. This handler mentions neither the selected index, nor the challenger key, nor the known-key table: the challenger key of the untracked non-Build native callbacks is shown to be irrelevant, because it reaches them only through backend and World leaves that never read it. For every selected index (a slot or the out-of-range index), challenger key, known-key table and nonce table, the actual tracked warm execution of every marked typed program that respects the challenge window (typed Build is the only callback while the marker is set), started from the embedded material table and an activity flag equal to the window start, has jointly with the tracker exactly the law of this tracked native run started from the projected native state. The window holds for every compiled marked initial-payload client, so its actual tracked warm execution from an inactive tracker is this slot-free tracked native run; two selections with the same material table therefore have the same joint law of result, native state and tracker. No freshness, nonce, secrecy, success or whole-run premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project cleanLocal)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish (Window TypedBuild)
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)

section Key

omit primitive in
/-- The native backend/World dictionary of the warm source chain does not read the challenger key: its leaves are backend and World queries only. -/
theorem dictionary_key (key other : CtxRomAuth.CtxKey) :
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native (n := n) setup codec route wire sign seed scalar candidate provider key =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native (n := n) setup codec route wire sign seed scalar candidate provider other := by
  funext query before
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.embedding,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual]
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.embedding,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual]

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The untracked native typed callbacks of the warm source chain do not depend on the challenger key. -/
theorem queries_key (key other : CtxRomAuth.CtxKey) :
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native (n := n) setup codec route wire sign seed scalar candidate provider key
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native (n := n) setup codec route wire sign seed scalar candidate provider other
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer := by
  have same := dictionary_key (n := n) setup codec route wire sign seed scalar candidate provider key other
  have other_same : ∀ query, RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native (n := n) setup codec route wire sign seed scalar
      candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native (n := n) setup codec route wire sign seed scalar
      candidate provider other checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query := by
    intro query
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native
    rw [same]
  have finish_same : ∀ index packet, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native (n := n) (P := P) setup codec route wire sign
      seed scalar candidate provider key mldsa index packet =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native (n := n) (P := P) setup codec route wire sign
      seed scalar candidate provider other mldsa index packet := by
    intro index packet
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.native
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.continued
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.prepared
    rw [same]
  funext query
  cases query with
  | inl coin => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native, other_same]
  | inr command => cases command <;> simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native, other_same, finish_same]

end Key

section Generic
variable {S X : Type}

omit primitive in
private theorem untracked_forward
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S ProbComp))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked lower)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work) = simulateQ lower work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked]

omit primitive in
/-- A forwarded (marker-free) frontend program never changes the tracker's activity flag, on every reachable outcome. -/
theorem active_support
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S ProbComp))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) (before : S × Tracker n)
    (result : X × (S × Tracker n))
    (reached : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run before)) :
    result.2.2.active = before.2.active := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward,
      StateT.run_bind] at reached
    obtain ⟨middle, first, rest⟩ := support_bind_exists reached
    have kept := ih middle.1 middle.2 rest
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, StateT.run, support_map,
      Set.mem_image] at first
    obtain ⟨raw, _, same⟩ := first
    rw [kept, ← same]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.annotate_active query raw.1 before.2

end Generic

section Native

/-- State of the tracked native run: the native frontend state of the warm source chain and the private slot tracker. -/
abbrev TrackedState (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa × Tracker n

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The tracked native typed callbacks: the typed Build is the tracked native frontend Build (with the record-request journal cleared as in the untracked chain), every other callback is the untracked native callback with the tracker kept. The challenger-key argument of the untracked callbacks is a fixed dummy; `queries_key` shows it is irrelevant. -/
noncomputable def typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT (TrackedState n KemSK ProviderState P mldsa) ProbComp)
  | .inr (.build handle application) => fun before =>
      (fun result => (result.1, ((cleanLocal result.2.1, result.2.2.1), result.2.2.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend setup codec route wire sign seed scalar candidate provider
          keyView failure allocation erased helper writer reservePeer mldsa handle application).run (before.1.1, (before.1.2, before.2))
  | query => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider
        (default : CtxRomAuth.CtxKey) checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration
        reservePeer reserveFrame erased helper writer query).run before.1

/-- The tracked native marked handler: typed callbacks as in `typed`, a private marker only sets the activity flag of the tracker. It takes no selected index, challenger key or known-key table. -/
noncomputable def native : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed
    (StateT (TrackedState n KemSK ProviderState P mldsa) ProbComp)
  | .inl query => typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query
  | .inr marker => fun before => pure ((), (before.1, { before.2 with active := marker }))

variable (key : CtxRomAuth.CtxKey) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

local notation "front" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
  keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual (n := n) setup codec route wire sign seed scalar candidate provider key

private theorem frame_step (nonces : Slot n → CtxRomAuth.CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ actual ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inl query)).run localState)).run
        (embed (table selectedSlot key knownKeys nonces) before, tracker) =
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ actual ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inl query)).run (cleanLocal localState))).run
        (embed (table selectedSlot key knownKeys nonces) before, tracker) := by
  have frame := RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler.query_source (n := n) setup checks wire sign
    selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder query localState
  have ran := congrArg (fun work => (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
    (simulateQ actual (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run
      (embed (table selectedSlot key knownKeys nonces) before, tracker)) frame
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, project, cleanLocal,
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.initialProject,
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.publicProject,
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.erase,
    RegistrationBeaconReferenceNativeRecord.erase, Prod.map, id_eq] at ran ⊢
  exact ran

private theorem build_step
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ actual ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front
        (.inl (.inr (.build handle application)))).run localState)).run (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run
        (project (localState, embed (table selectedSlot key knownKeys nonces) before), tracker) := by
  rw [frame_step setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys placeholder nonces]
  have built := RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.handler_source setup codec route wire sign seed scalar
    candidate provider key keyView failure allocation erased helper writer reservePeer selectedSlot knownKeys placeholder converted length nonces
    checks mldsa selectedOwner selectedAccept publicPrekey reserveRegistration reserveFrame handle application (cleanLocal localState) before tracker
  have cleaned := congrArg (Functor.map (fun result => (result.1, ((cleanLocal result.2.1, result.2.2.1), result.2.2.2)))) built
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate, StateT.run, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontendProject, Prod.map, id_eq] at cleaned
  simp only [typed, project, StateT.run]
  exact cleaned

private theorem other_step
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (unfolded : typed (n := n) setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query =
      fun (before : TrackedState n KemSK ProviderState P mldsa) => (fun result => (result.1, (result.2, before.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider
          (default : CtxRomAuth.CtxKey) checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration
          reservePeer reserveFrame erased helper writer query).run before.1)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) (inactive : tracker.active = false) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ actual ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inl query)).run localState)).run
        (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run
        (project (localState, embed (table selectedSlot key knownKeys nonces) before), tracker) := by
  rw [frame_step setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys placeholder nonces,
    unfolded]
  have raw := RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.query_inactive setup codec route wire sign seed scalar
    candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces query (cleanLocal localState) before tracker inactive
  rw [raw, queries_key setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key default]
  rfl

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other

set_option maxHeartbeats 400000 in
/-- Every actual typed frontend callback, run under the tracked warm dictionary from any embedded material table, has jointly with the tracker the law of the slot-free tracked native callback from the projected native state, provided the tracker is inactive or the callback is a typed Build. -/
theorem query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) (allowed : tracker.active = false ∨ TypedBuild query) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ actual ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inl query)).run localState)).run
        (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run
        (project (localState, embed (table selectedSlot key knownKeys nonces) before), tracker) := by
  cases query with
  | inl coin =>
    exact other_step setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys placeholder
      converted length nonces (.inl coin) rfl localState before tracker
      (allowed.resolve_right (by rintro ⟨handle, application, same⟩; cases same))
  | inr command => cases command <;> first
    | exact build_step setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys placeholder
        converted length nonces _ _ localState before tracker
    | exact other_step setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys placeholder
        converted length nonces _ rfl localState before tracker
        (allowed.resolve_right (by rintro ⟨handle, application, same⟩; cases same))

omit primitive in
private theorem handler_inl {S : Type}
    (typedFront : QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT S (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK))))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (localState : S) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler typedFront (.inl query)).run localState =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((typedFront query).run localState) := rfl

omit primitive in
private theorem actual_tracked (key : CtxRomAuth.CtxKey) :
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual (n := n) setup codec route wire sign seed scalar candidate provider key =
      RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n) setup codec route wire sign seed scalar candidate provider key) := rfl

set_option maxHeartbeats 200000 in
/-- Every outcome of an actual typed callback under the tracked warm dictionary leaves the source state an embedded material table with the same table. -/
theorem query_image (nonces : Slot n → CtxRomAuth.CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.Target n KemSK ProviderState)
    (reached : result ∈ support ((simulateQ actual
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inl query)).run localState)).run
        (embed (table selectedSlot key knownKeys nonces) before, tracker))) :
    ∃ after : State n KemSK ProviderState, result.2.1 = embed (table selectedSlot key knownKeys nonces) after := by
  rw [handler_inl, actual_tracked] at reached
  have mapped := Set.mem_image_of_mem (Prod.map id Prod.fst) reached
  rw [← support_map, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_erases, untracked_forward] at mapped
  have evaluated : (result.1.1, (result.1.2, result.2.1)) ∈ support
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n) setup codec route wire sign seed scalar candidate provider key)
        (front query)).run (localState, embed (table selectedSlot key knownKeys nonces) before)) := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate StateT.run
    rw [support_map]
    exact Set.mem_image_of_mem (fun raw => (raw.1.1, (raw.1.2, raw.2))) mapped
  exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.query_image setup codec route wire sign seed scalar candidate provider key
    checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder nonces query localState before _ evaluated

set_option maxHeartbeats 400000 in
/-- Every marked typed program that respects the challenge window (only typed Build callbacks while the marker is set), run under the actual tracked warm dictionary from any embedded material table and a tracker whose activity flag equals the window start, has jointly with the tracker the law of the slot-free tracked native run from the projected native state. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) {X : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed X) (start finish : Bool)
    (window : Window TypedBuild work start finish)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) (active : tracker.active = start) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ actual (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile front work localState)).run
        (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (simulateQ (native setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run
        (project (localState, embed (table selectedSlot key knownKeys nonces) before), tracker) := by
  induction work using OracleComp.inductionOn generalizing start localState before tracker with
  | pure value =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    cases query with
    | inl query =>
      obtain ⟨allowed, rest⟩ := (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_query_inl
        TypedBuild query next start finish).mp window
      have step := query_source setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys placeholder
        converted length nonces query localState before tracker
        (by cases start with
          | false => exact Or.inl active
          | true => exact Or.inr (allowed rfl))
      have unfolded : native (n := n) setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inl query) =
        typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query := rfl
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, map_bind]
      rw [unfolded, ← step, bind_map_left]
      apply OracleComp.bind_congr_of_forall_mem_support
      rintro ⟨⟨answer, afterLocal⟩, afterSource, afterTracker⟩ reached
      obtain ⟨after, same⟩ := query_image setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
        publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys
        placeholder nonces query localState before tracker _ reached
      rw [handler_inl, actual_tracked] at reached
      have kept := active_support
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n) setup codec route wire sign seed scalar candidate provider key)
        ((front query).run localState) (embed (table selectedSlot key knownKeys nonces) before, tracker) _ reached
      dsimp only at same kept
      subst same
      exact ih answer start (rest answer) afterLocal after afterTracker (kept.trans active)
    | inr marker =>
      have rest := (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_query_inr
        TypedBuild marker next start finish).mp window
      have marked : (simulateQ actual ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inr marker)).run localState)).run
          (embed (table selectedSlot key knownKeys nonces) before, tracker) =
          pure (((), localState), (embed (table selectedSlot key knownKeys nonces) before, { tracker with active := marker })) := by
        rw [actual_tracked]
        exact RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.marker_run front
          (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n) setup codec route wire sign seed scalar candidate provider key)
          marker localState (embed (table selectedSlot key knownKeys nonces) before, tracker)
      have unfolded : (native (n := n) setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr marker)).run
            (project (localState, embed (table selectedSlot key knownKeys nonces) before), tracker) =
          pure ((), (project (localState, embed (table selectedSlot key knownKeys nonces) before), { tracker with active := marker })) := rfl
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, map_bind]
      rw [marked, unfolded, pure_bind, pure_bind]
      exact ih () marker rest localState before { tracker with active := marker } rfl

/-- The complete marked initial-payload client, run under the actual tracked warm dictionary from any embedded material table (any selected index, challenger key, known-key table and nonces) and an inactive tracker, has jointly with the tracker the law of the slot-free tracked native run of the same compiled typed program from the projected native state. -/
theorem initial_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (crypto : Pqxdh.Crypto) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) {X : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec X)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) (inactive : tracker.active = false) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ actual (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile front
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) localState)).run
        (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (simulateQ (native setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor))).run
        (project (localState, embed (table selectedSlot key knownKeys nonces) before), tracker) :=
  program_source setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot knownKeys placeholder
    converted length nonces _ false false
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.initial_window crypto wire serverKeyId bounds bit work monitor)
    localState before tracker inactive

end Native

section Corollaries

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (placeholder : ratchet.RatchetMaterial)

/-- Two selections (selected index, challenger key, known-key table, nonces) with the same material table give the complete marked initial-payload client the same joint law of result, native state and tracker under the actual tracked warm dictionary, from an inactive tracker. -/
theorem initial_common
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (firstSlot secondSlot : Nat) (firstKey secondKey : CtxRomAuth.CtxKey) (firstKnown secondKnown : Nat → CtxRomAuth.CtxKey)
    (firstNonces secondNonces : Slot n → CtxRomAuth.CtxNonce)
    (same : table firstSlot firstKey firstKnown firstNonces = table secondSlot secondKey secondKnown secondNonces)
    (crypto : Pqxdh.Crypto) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) {X : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec X)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) (inactive : tracker.active = false) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual (n := n) setup codec route wire sign seed scalar
          candidate provider firstKey)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept
            publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer firstSlot firstKnown placeholder)
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) localState)).run
        (embed (table firstSlot firstKey firstKnown firstNonces) before, tracker) =
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual (n := n) setup codec route wire sign seed scalar
          candidate provider secondKey)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept
            publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer secondSlot secondKnown placeholder)
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) localState)).run
        (embed (table secondSlot secondKey secondKnown secondNonces) before, tracker) := by
  rw [initial_source setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer firstKey firstSlot firstKnown placeholder
      converted length firstNonces crypto serverKeyId bounds bit work monitor localState before tracker inactive,
    initial_source setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer secondKey secondSlot secondKnown placeholder
      converted length secondNonces crypto serverKeyId bounds bit work monitor localState before tracker inactive, same]

/-- The warm CTX-source program of `WarmCtxSource.sourceProgram` (the form produced by `WarmCtxSource.client_source` from the actual CTX client), with any selected index, challenger key, known-key table and nonces and an inactive tracker, has jointly with the tracker the law of the slot-free tracked native run from the projected native state. -/
theorem source_program
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (key : CtxRomAuth.CtxKey) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) {X : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec X)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (initialComponent : AdaptiveCtxDynamicKnownKeys.SourceState) (inactive : tracker.active = false) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.sourceProgram setup checks codec route wire mldsa sign seed scalar
        candidate provider (table selectedSlot key knownKeys nonces) key selectedOwner selectedAccept keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor
        frontBefore closeBefore tracker initialComponent =
      (simulateQ (native setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
        (setup.dh.publicKey scalar) keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto wire serverKeyId bounds
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor))).run
        (project (frontBefore, embed (table selectedSlot key knownKeys nonces) (closeBefore, initialComponent)), tracker) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.sourceProgram
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.embed
  exact initial_source setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
    (setup.dh.publicKey scalar) keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key selectedSlot
    knownKeys placeholder converted length nonces setup.source.crypto serverKeyId bounds bit work monitor frontBefore (closeBefore, initialComponent)
    tracker inactive

/-- Erasing the tracker from a tracked native typed callback gives the untracked native typed callback of the warm source chain (with any challenger key). -/
theorem typed_erases (key : CtxRomAuth.CtxKey) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : TrackedState n KemSK ProviderState P mldsa) :
    Prod.map id Prod.fst <$> (typed setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider
        key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer query).run before.1 := by
  rw [queries_key setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer key default]
  have other : ∀ (work : StateT (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa)
      ProbComp (RegistrationNativeRawAdapter.TypedSpec.Range query)),
      Prod.map id Prod.fst <$> (fun result => (result.1, (result.2, before.2))) <$> work.run before.1 = work.run before.1 := by
    intro work
    simp only [Functor.map_map, Prod.map, id_eq, Prod.mk.eta, id_map']
  cases query with
  | inl coin => exact other _
  | inr command => cases command with
    | build handle application =>
      have built := congrArg (Functor.map (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult mldsa))
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedBuild.frontend_erases setup codec route wire sign seed scalar candidate
          provider keyView failure allocation erased helper writer reservePeer mldsa handle application (before.1.1, (before.1.2, before.2)))
      simp only [Functor.map_map] at built
      simp only [typed, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native, StateT.run, Functor.map_map]
      exact built
    | _ => exact other _

end Corollaries


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.dictionary_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.dictionary_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.queries_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.queries_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.active_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.active_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.TrackedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.TrackedState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.query_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.query_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.initial_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.initial_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.initial_common

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.typed_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFrontend.typed_erases

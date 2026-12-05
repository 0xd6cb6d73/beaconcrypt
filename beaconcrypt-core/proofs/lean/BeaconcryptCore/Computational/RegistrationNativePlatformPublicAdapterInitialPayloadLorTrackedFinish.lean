-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend
/-! The private challenge-slot tracker never records a slot while it is inactive, and the marked initial-payload client keeps it inactive everywhere except inside the single bracketed challenge Build. Hence every Finish (and every other callback outside that bracket) runs with an inactive tracker, and the existing untracked warm frontend source lemmas apply to it with the tracker carried along unchanged; no tracked copy of the Finish chain is needed.

The first part shows that `capture` and `annotate` are the identity on an inactive tracker and never change the activity flag, so a forwarded frontend program run under the tracker with an inactive tracker is exactly the untracked run with the tracker kept (`inactive_run`).

The second part defines `Window allowed work start finish` for programs over an interface extended by the private Boolean marker: the marker flag starts at `start`, every marker query sets it, while it is `true` only `allowed` queries occur, and every result is reached with flag `finish`. It is closed under binding and mapping, and forwarded marker-free programs satisfy it from `false` to `false`. The marked client (`MarkedClient.compile`) satisfies the window for native Build queries (`client_window`): ordinary callbacks are forwarded and marker-free, and an admitted challenge is exactly marker `true`, one native Build, marker `false`. Lowering through the native parser and ledger (`MarkedLower.handler`) turns a native Build into exactly one typed Build query, so the compiled typed program satisfies the window for typed Build queries (`initial_window`). In particular a typed Finish query can only occur with the flag `false` (`window_finish`).

The third part is the per-callback source statement used with this window: every literal typed frontend callback (`query_inactive`, with the configuration resources of `WarmFrontendQueries.query_source_raw`) and in particular Finish (`finish_inactive`, with no resource premise, from `WarmFrontendFinish.source`), run under the tracked warm dictionary `WarmTrackedSource.actual` with an inactive tracker from any warm material table, has the joint law of the Codex native callback with the tracker unchanged. A marker callback only sets the activity flag (`marker_run`). All statements are exact equalities or structural facts about the actual compiled program; there is no loss term, no cryptographic premise and no caller-supplied execution equality. The activity premise of `query_inactive` and `finish_inactive` is discharged by the window invariant together with the inactive initial tracker. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)

section Inactive
variable {n : Nat} {KemSK X : Type}

/-- An inactive tracker ignores every demand reply. -/
theorem capture_inactive (answer : Option (Choice n)) (before : Tracker n) (inactive : before.active = false) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture answer before = before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
  split
  · rfl
  · simp only [inactive, Bool.false_eq_true, ite_false]

/-- Recording a demand reply never changes the activity flag. -/
theorem capture_active (answer : Option (Choice n)) (before : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture answer before).active = before.active := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- An inactive tracker ignores the reply of every frontend query. -/
theorem annotate_inactive (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (answer : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Range query) (before : Tracker n)
    (inactive : before.active = false) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query answer before = before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate
  split
  · exact capture_inactive _ before inactive
  · rfl

/-- Annotating a frontend reply never changes the activity flag. -/
theorem annotate_active (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (answer : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Range query) (before : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query answer before).active = before.active := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate
  split
  · exact capture_active _ before
  · rfl

/-- A forwarded frontend program run under the tracker with an inactive tracker is the untracked run over the same lower interpreter, with the tracker unchanged. -/
theorem inactive_run {ι : Type} {base : OracleSpec.{0, 0} ι} {S : Type}
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp base)))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (before : S × Tracker n) (inactive : before.2.active = false) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run before =
      (fun result => (result.1, (result.2, before.2))) <$> (simulateQ lower work).run before.1 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    have leaf : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower (.inl query)).run before =
        (fun result => (result.1, (result.2, before.2))) <$> (lower query).run before.1 := by
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, StateT.run,
        annotate_inactive _ _ _ inactive]
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward,
      StateT.run_bind, leaf, bind_map_left, map_bind]
    apply bind_congr
    intro result
    exact ih result.1 (result.2, before.2) inactive

end Inactive

section Window
variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {A B : Type}

/-- The marker window of a program over an interface extended by the private Boolean marker: starting with marker flag `start`, every marker query sets the flag, every query issued while the flag is `true` is `allowed`, and every result is reached with flag `finish`. -/
def Window (allowed : ι → Prop) (work : OracleComp (spec + (Bool →ₒ Unit)) A) : Bool → Bool → Prop :=
  OracleComp.construct (C := fun _ => Bool → Bool → Prop)
    (fun _ start finish => start = finish)
    (fun query _ rest start finish => match query with
      | .inl query => (start = true → allowed query) ∧ ∀ reply, rest reply start finish
      | .inr marker => rest () marker finish) work

/-- A pure program is in the window exactly when it starts and finishes with the same flag. -/
theorem window_pure (allowed : ι → Prop) (value : A) (start finish : Bool) :
    Window (spec := spec) allowed (pure value) start finish ↔ start = finish := Iff.rfl

/-- An interface query is allowed by the current flag and every continuation stays in the window. -/
theorem window_query_inl (allowed : ι → Prop) (query : ι)
    (next : spec.Range query → OracleComp (spec + (Bool →ₒ Unit)) A) (start finish : Bool) :
    Window allowed (((spec + (Bool →ₒ Unit)).query (.inl query) : OracleComp (spec + (Bool →ₒ Unit)) (spec.Range query)) >>= next) start finish ↔
      (start = true → allowed query) ∧ ∀ reply, Window allowed (next reply) start finish := Iff.rfl

/-- A marker query sets the flag for its continuation. -/
theorem window_query_inr (allowed : ι → Prop) (marker : Bool)
    (next : Unit → OracleComp (spec + (Bool →ₒ Unit)) A) (start finish : Bool) :
    Window allowed (((spec + (Bool →ₒ Unit)).query (.inr marker) : OracleComp (spec + (Bool →ₒ Unit)) Unit) >>= next) start finish ↔
      Window allowed (next ()) marker finish := Iff.rfl

/-- The window is closed under sequencing through an intermediate flag. -/
theorem window_bind (allowed : ι → Prop) (work : OracleComp (spec + (Bool →ₒ Unit)) A)
    (next : A → OracleComp (spec + (Bool →ₒ Unit)) B) (start middle finish : Bool)
    (first : Window allowed work start middle) (rest : ∀ value, Window allowed (next value) middle finish) :
    Window allowed (work >>= next) start finish := by
  induction work using OracleComp.inductionOn generalizing start with
  | pure value =>
    have same : start = middle := (window_pure allowed value start middle).mp first
    subst same
    simpa only [pure_bind] using rest value
  | query_bind query cont ih =>
    rw [bind_assoc]
    rcases query with query | marker
    · have current := (window_query_inl allowed query cont start middle).mp first
      exact (window_query_inl allowed query _ start finish).mpr ⟨current.1, fun reply => ih reply start (current.2 reply)⟩
    · have current := (window_query_inr allowed marker cont start middle).mp first
      exact (window_query_inr allowed marker _ start finish).mpr (ih () marker current)

/-- Mapping the result keeps a program in its window. -/
theorem window_map (allowed : ι → Prop) (observe : A → B) (work : OracleComp (spec + (Bool →ₒ Unit)) A)
    (start finish : Bool) (window : Window allowed work start finish) :
    Window allowed (observe <$> work) start finish := by
  rw [map_eq_bind_pure_comp]
  exact window_bind allowed work _ start finish finish window fun value => (window_pure allowed _ finish finish).mpr rfl

/-- Every forwarded marker-free program is in the window from `false` to `false`, for every allowed-query predicate. -/
theorem window_forward (allowed : ι → Prop) (forward : QueryImpl spec (OracleComp (spec + (Bool →ₒ Unit))))
    (forwarding : ∀ query, forward query =
      ((spec + (Bool →ₒ Unit)).query (.inl query) : OracleComp (spec + (Bool →ₒ Unit)) (spec.Range query)))
    (work : OracleComp spec A) : Window allowed (simulateQ forward work) false false := by
  induction work using OracleComp.inductionOn with
  | pure value => exact (window_pure allowed value false false).mpr rfl
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, forwarding]
    exact (window_query_inl allowed query _ false false).mpr ⟨fun active => (Bool.false_ne_true active).elim, ih⟩

end Window

section Marked
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Native Monitor nativeQuery)
variable {A : Type}

/-- A native query is a public native Build command. -/
def NativeBuild (query : RegistrationNativeInterface.Query) : Prop :=
  ∃ session payload, query = nativeQuery (.inr (.build session payload))

/-- A typed raw-adapter query is a typed Build command. -/
def TypedBuild (query : RegistrationNativeRawAdapter.TypedSpec.Domain) : Prop :=
  ∃ handle application, query = .inr (.build handle application)

/-- Every ordinary marked callback (including Finish) is forwarded and marker-free, hence in the native-Build window from `false` to `false`. -/
theorem ordinary_window (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) (before : Monitor) :
    Window NativeBuild ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.ordinary query).run before) false false :=
  window_forward NativeBuild RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward (fun _ => rfl) _

/-- An admitted challenge is marker `true`, one native Build and marker `false`; a refused challenge issues nothing. Both are in the native-Build window from `false` to `false`. -/
theorem challenge_window (bit : Bool) (session : Nat) (left right : Slice U8) (before : Monitor) :
    Window NativeBuild ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run before)
      false false := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run]
  split
  · refine (window_query_inr _ true _ false false).mpr ?_
    refine (window_query_inl _ _ _ true false).mpr ⟨fun _ => ⟨session, _, rfl⟩, fun reply => ?_⟩
    exact (window_query_inr _ false _ false false).mpr rfl
  · exact (window_pure _ _ false false).mpr rfl

/-- The complete marked initial-payload client is in the native-Build window from `false` to `false`: the tracker is active only during the one bracketed challenge Build. -/
theorem client_window (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : Monitor) :
    Window NativeBuild (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work before) false false := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile, simulateQ_pure, StateT.run_pure]
    exact (window_pure _ _ false false).mpr rfl
  | query_bind query next ih =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind]
    refine window_bind _ _ _ false false false ?_ fun result => ih result.1 result.2
    rcases query with query | command
    · exact ordinary_window query before
    · cases command with
      | build session left right => exact challenge_window bit session left right before

/-- The native parser and ledger lower a native Build command to exactly one typed Build query. -/
theorem build_lower_window (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (session : Nat) (payload : Option (Slice U8))
    (before : RegistrationNativeLedger.State) :
    Window TypedBuild ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds
      (.inl (nativeQuery (.inr (.build session payload))))).run before) true true := by
  have query : nativeQuery (.inr (.build session payload)) =
      .inl (.inr (RegistrationNativeInterface.Command.build session (payload.map TranscriptAuthParts.absSlice))) := rfl
  rw [query]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original, QueryImpl.apply_compose,
    RegistrationNativeInterface.observeFull, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    QueryImpl.mapStateTBase, StateT.run_bind, StateT.run_mk, StateT.run_pure, RegistrationNativeLedger.handler]
  simp only [StateT.run, simulateQ_map, simulateQ_spec_query, RegistrationNativeRawAdapter.adapter,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed, bind_map_left]
  exact (window_query_inl TypedBuild _ _ true true).mpr ⟨fun _ => ⟨session, _, rfl⟩, fun _ => (window_pure _ _ true true).mpr rfl⟩

/-- Every lowered native query is forwarded and marker-free. -/
theorem native_lower_window (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.Query)
    (before : RegistrationNativeLedger.State) :
    Window TypedBuild ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds
      (.inl query)).run before) false false :=
  window_forward TypedBuild RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed (fun _ => rfl) _

/-- A lowered marker query sets the flag. -/
theorem marker_lower_window (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (marker start : Bool) (before : RegistrationNativeLedger.State) :
    Window TypedBuild ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds
      (.inr marker)).run before) start marker :=
  (window_query_inr TypedBuild marker _ start marker).mpr ((window_pure _ _ marker marker).mpr rfl)

/-- Lowering through the native parser and ledger maps the native-Build window to the typed-Build window. -/
theorem lower_window (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec A) (start finish : Bool)
    (window : Window NativeBuild work start finish) (before : RegistrationNativeLedger.State) :
    Window TypedBuild ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds)
      work).run before) start finish := by
  induction work using OracleComp.inductionOn generalizing start before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact (window_pure _ _ start finish).mpr ((window_pure _ value start finish).mp window)
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases query with query | marker
    · have current := (window_query_inl NativeBuild query next start finish).mp window
      refine window_bind _ _ _ start start finish ?_ fun result => ih result.1 start (current.2 result.1) result.2
      cases start
      · exact native_lower_window crypto wire serverKeyId bounds query before
      · obtain ⟨session, payload, rfl⟩ := current.1 rfl
        exact build_lower_window crypto wire serverKeyId bounds session payload before
    · have current := (window_query_inr NativeBuild marker next start finish).mp window
      exact window_bind _ _ _ start marker finish (marker_lower_window crypto wire serverKeyId bounds marker start before)
        fun result => ih result.1 marker current result.2

/-- The complete compiled typed program of the marked initial-payload client is in the typed-Build window from `false` to `false`. -/
theorem initial_window (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (monitor : Monitor) :
    Window TypedBuild (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) false false :=
  lower_window crypto wire serverKeyId bounds _ false false (client_window bit work monitor) RegistrationNativeLedger.empty

/-- A typed Finish query is not a typed Build query. -/
theorem finish_not_build (index : Nat) (packet : Option registration.ResponsePacket) :
    ¬ TypedBuild (.inr (.finish index packet)) := by
  rintro ⟨handle, application, equal⟩
  cases equal

/-- In the typed-Build window a typed Finish query only occurs while the marker flag is `false`, i.e. with an inactive tracker. -/
theorem window_finish (index : Nat) (packet : Option registration.ResponsePacket)
    (next : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.finish index packet)) →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A) (start finish : Bool)
    (window : Window TypedBuild ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.query (.inl (.inr (.finish index packet))) :
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed _) >>= next) start finish) :
    start = false := by
  cases start
  · rfl
  · exact (finish_not_build index packet (((window_query_inl TypedBuild _ next true finish).mp window).1 rfl)).elim

end Marked

section Source
open BeaconcryptCore.Refinement
open CtxRomAuth
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project)
variable {n : Nat} {ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-- A marker callback of the marked frontend, run under the tracker over any lower interpreter, only sets the activity flag. -/
theorem marker_run {S T : Type} {J : Type} {lowerBase : OracleSpec.{0, 0} J}
    (typedFront : QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT S (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK))))
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT T (OracleComp lowerBase)))
    (marker : Bool) (localState : S) (before : T × Tracker n) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler typedFront (.inr marker)).run localState)).run before =
      pure (((), localState), (before.1, { before.2 with active := marker })) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler, StateT.run, simulateQ_bind,
    simulateQ_spec_query, simulateQ_pure, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler]
  rfl

variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)
variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

local notation "front" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
  keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder

/-- Every literal typed frontend callback, forwarded into the marked frontend and run under the tracked warm dictionary with an inactive tracker from any warm material table, has the joint law of the native callback of `WarmFrontendQueries.native` with the tracker unchanged. -/
theorem query_inactive
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) (inactive : tracker.active = false) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inl query)).run localState)).run
          (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (fun result => (result.1, (result.2, tracker))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
          checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          query).run (localState, view (embed (table selectedSlot key knownKeys nonces) before)) := by
  have raw := RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.query_source_raw setup codec route wire sign seed scalar
    candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces query localState before
  have kept := congrArg (Functor.map (fun result => (result.1, (result.2, tracker)))) raw
  have run := inactive_run
    (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
    ((front query).run localState) (embed (table selectedSlot key knownKeys nonces) before, tracker) inactive
  change (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key))
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ((front query).run localState))).run
          (embed (table selectedSlot key knownKeys nonces) before, tracker) = _
  rw [run]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate, StateT.run, Functor.map_map,
    Prod.map, id_eq] at kept ⊢
  exact kept

/-- The actual frontend Finish, run under the tracked warm dictionary with an inactive tracker from any warm material table, has the joint law of the native Finish of `WarmFrontendFinish.native` with the tracker unchanged; its material demand cannot record a slot. -/
theorem finish_inactive (nonces : Slot n → CtxNonce) (index : Nat) (packet : Option registration.ResponsePacket)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (tracker : Tracker n) (inactive : tracker.active = false) :
    (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front (.inl (.inr (.finish index packet)))).run localState)).run
          (embed (table selectedSlot key knownKeys nonces) before, tracker) =
      (fun result => (result.1, (result.2, tracker))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native setup codec route wire sign seed scalar candidate provider key
          mldsa index packet).run (localState, view (embed (table selectedSlot key knownKeys nonces) before)) := by
  have raw := RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.source setup codec route wire sign seed scalar
    candidate provider key selectedSlot knownKeys nonces mldsa index packet localState before
  have kept := congrArg (Functor.map (fun result => (result.1, (result.2, tracker)))) raw
  have run := inactive_run
    (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
    ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish (n := n) setup wire mldsa selectedSlot knownKeys index packet).run localState)
    (embed (table selectedSlot key knownKeys nonces) before, tracker) inactive
  change (fun result => (result.1.1, (project (result.1.2, result.2.1), result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key))
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
          ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish (n := n) setup wire mldsa selectedSlot knownKeys index packet).run
            localState))).run
          (embed (table selectedSlot key knownKeys nonces) before, tracker) = _
  rw [run]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate, StateT.run, Functor.map_map,
    Prod.map, id_eq] at kept ⊢
  exact kept

end Source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.capture_inactive' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.capture_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.capture_active' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.capture_active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.annotate_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.annotate_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.annotate_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.annotate_active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.inactive_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.inactive_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.Window' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.Window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_pure' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_query_inl' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_query_inl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_query_inr' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_query_inr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_forward' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.NativeBuild' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.NativeBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.TypedBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.TypedBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.ordinary_window' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.ordinary_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.challenge_window' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.challenge_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.client_window' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.client_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.build_lower_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.build_lower_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.native_lower_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.native_lower_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.marker_lower_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.marker_lower_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.lower_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.lower_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.initial_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.initial_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.finish_not_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.finish_not_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.window_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.marker_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.marker_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.query_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.query_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.finish_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedFinish.finish_inactive

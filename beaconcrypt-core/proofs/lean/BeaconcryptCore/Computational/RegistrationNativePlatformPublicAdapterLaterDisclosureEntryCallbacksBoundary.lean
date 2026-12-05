-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface
/-! Boundary layer of the later-disclosure entry callbacks.

The indexed archival template reads the Native client state only through its Get oracle. This module proves that the template consumes every Get answer exclusively through three observations: the parsed-Accept counter, the classical owner fields and the recorded Server ephemeral scalar. The template is rewritten exactly as a program over a projected Get oracle (`program_view`), so any two Get answers with the same projection give the same complete program, including the captured classical archive, the normalized reveal set, the first reply and the adaptive post continuation (`get_projection`). In particular a Get answered with the zero-root rendering of the entry state is indistinguishable from one rendered with the private roots (`get_shadow`); no equality of whole Native getters is claimed.

It also fixes the two remaining bookkeeping coordinates of the entry-state source relation. Cold restoration of the startup client is exactly the cold Word state, because every supported Native startup installs no Server session (`start_sessions`, `cold_start`). The private Word root trace of the indexed archival service is append-only and write-only: each run on a history equals the run on the empty history with that history prepended to the produced trace, so no reply and no other state coordinate reads it (`service_appendOnly`, `trace_write_only`, `service_restore`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native restore)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P Value : Type}

/-! ## Root-independent Get observations -/

/-- The parsed-Accept counter of a rendered entry state is the stored counter. -/
theorem parsedAccepts_native (roots : Roots) (before : State n mlSource KemSK P) :
    (native roots before).parsedAccepts = before.parsedAccepts := rfl

/-- The classical owner fields of a rendered entry state do not depend on the root rendering. -/
theorem fields_native (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (roots other : Roots) (before : State n mlSource KemSK P) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created (native roots before) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created (native other before) := rfl

/-- The recorded Server ephemeral observation of a rendered entry state does not depend on the root rendering. -/
theorem ephemeral_native (roots other : Roots) (before : State n mlSource KemSK P) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (native roots before) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (native other before) := rfl

/-! ## Cold startup -/

/-- Cold entry state built from the startup client and platform. -/
def coldOf (client : RegistrationNativeKemServerState.State n mlSource) (previous : P) : State n mlSource KemSK P :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold client.server.control
    client.server.pin client.server.consumed client.server.world client.beacons client.parsedAccepts previous
    (RegistrationNativeSecretWordKemPool.empty, none)

/-- Cold restoration is the actual cold Word state for a startup client without Server sessions. -/
theorem cold_source (roots : Roots) (client : RegistrationNativeKemServerState.State n mlSource) (previous : P)
    (empty : client.server.sessions = []) :
    restore roots [] (coldOf (KemSK := KemSK) client previous) =
      RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK) (client, previous) := by
  rcases client with ⟨⟨control, pin, consumed, sessions, world⟩, beacons, parsedAccepts⟩
  simp only at empty
  subst empty
  rfl

/-- Every reached successful frontend construction installs no Server session. -/
theorem frontend_start_sessions {Auxiliary : Type}
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (publicKey : Std.Array U8 1952#usize) (auxiliary : Auxiliary) (world : PqxdhRecordLiftWorld.State n)
    (result : RustM (core.option.Option (RegistrationWorldServerFrontend.State n Auxiliary)) × PqxdhRecordLiftWorld.State n)
    (supported : result ∈ support ((RegistrationWorldServerFrontend.start created publicKey auxiliary).run world))
    (state : RegistrationWorldServerFrontend.State n Auxiliary) (installed : result.1 = .ok (.Some state)) :
    state.sessions = [] := by
  simp only [RegistrationWorldServerFrontend.start, StateT.run, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff] at supported
  obtain ⟨_, _, pinned, _, rfl⟩ := supported
  revert installed
  generalize pinned.1 = option
  cases option with
  | ok value =>
    cases value with
    | none => intro installed; cases installed
    | some pin => intro installed; cases installed; rfl
  | fail error => intro installed; cases installed
  | div => intro installed; cases installed

/-- Every supported actual Native startup has no Server session in its projected client state. -/
theorem start_sessions {ι : Type} {base : OracleSpec ι} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (mlSource : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat)
    (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup mlSource ensureInit identityIndex serverKeyId)) :
    (RegistrationNativeKemServerState.project initial.state).server.sessions = [] := by
  simp only [RegistrationNativeExperiment.start, support_bind, Set.mem_iUnion] at supported
  obtain ⟨constructed, _, reached⟩ := supported
  split at reached
  · simp at reached
  · simp only [support_bind, Set.mem_iUnion] at reached
    obtain ⟨generated, _, reached⟩ := reached
    split at reached
    · simp at reached
    · simp only [support_bind, Set.mem_iUnion] at reached
      obtain ⟨initialized, member, reached⟩ := reached
      split at reached
      · rename_i state installed
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at reached
        subst reached
        exact frontend_start_sessions _ _ _ _ initialized member state installed
      · simp at reached

/-- Cold restoration of every supported actual startup is exactly the cold Word state used by the indexed archival client. -/
theorem cold_start {ι : Type} {base : OracleSpec ι} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (mlSource : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat)
    (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup mlSource ensureInit identityIndex serverKeyId))
    (roots : Roots) (previous : P) :
    restore roots [] (coldOf (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous) =
      RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK)
        (RegistrationNativeKemServerState.project initial.state, previous) :=
  cold_source roots _ previous (start_sessions setup mlSource ensureInit identityIndex serverKeyId initial supported)

/-! ## The template reads Get only through a projection -/

/-- The three Get observations consumed by the template: parsed-Accept counter, classical fields and ephemeral scalar. -/
abbrev Projection := Nat × Archive × Archive

/-- Projection of one Get answer. -/
noncomputable def project (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (client : RegistrationNativeKemServerState.State n mlSource) : Projection :=
  (client.parsedAccepts, RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created client,
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral client)

/-- The root-free view of an entry state: its projection under the zero-root rendering. -/
noncomputable def view (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (before : State n mlSource KemSK P) : Projection :=
  project created (native zeroRoots before)

/-- Every root rendering of an entry state has the root-free view as its projection. -/
theorem project_native (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (roots : Roots) (before : State n mlSource KemSK P) :
    project created (native roots before) = view created before := rfl

/-- Indexed template oracle with the Native Get oracle replaced by its projection. -/
abbrev ViewSpec := RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
  ((Unit →ₒ Projection) + RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post)

/-- Answer projected Get queries by projecting an actual Get answer; all other queries are forwarded. -/
noncomputable def observe (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) :
    QueryImpl ViewSpec (OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)))
  | .inl query => (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).query (.inl query)
  | .inr (.inl ()) => project created <$>
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).query (.inr (.inl ()))
  | .inr (.inr query) =>
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).query (.inr (.inr query))

/-- The low-callback capture of the template, written over projected Get answers. -/
noncomputable def viewAnnotated :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low (StateT Archive (OracleComp ViewSpec)) :=
  fun query past => do
    let before ← ViewSpec.query (.inr (.inl ()))
    let reply ← ViewSpec.query (.inl (before.1, query))
    let after ← ViewSpec.query (.inr (.inl ()))
    pure (reply, past ++ before.2.1 ++ (after.2.1 ++ after.2.2))

/-- The adaptive post interface of the template over the projected oracle. -/
noncomputable def viewPost :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post (OracleComp ViewSpec) :=
  fun query => ViewSpec.query (.inr (.inr query))

/-- The complete template over projected Get answers: same capture, normalized reveal and adaptive post continuation. -/
noncomputable def viewProgram (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n mlSource) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post Bool) :
    OracleComp ViewSpec Bool := do
  let result ← (simulateQ viewAnnotated first).run past
  let terminal ← ViewSpec.query (.inr (.inl ()))
  simulateQ viewPost (after (.ok result.1) (disclose
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created initial ++ result.2 ++ terminal.2.1)))

private theorem annotated_view (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (query : RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low.Domain) (past : Archive) :
    simulateQ (observe (n := n) (mlSource := mlSource) created) ((viewAnnotated query).run past) =
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated created query).run past := by
  simp only [viewAnnotated, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated, StateT.run,
    simulateQ_bind, simulateQ_spec_query, observe, simulateQ_pure, bind_map_left]
  rfl

private theorem annotated_program_view
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (first : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low Value) (past : Archive) :
    simulateQ (observe (n := n) (mlSource := mlSource) created) ((simulateQ viewAnnotated first).run past) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated created) first).run past :=
  simulateQ_StateT_compose viewAnnotated (observe created)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated created) (annotated_view created) first past

private theorem post_view (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post Value) :
    simulateQ (observe (n := n) (mlSource := mlSource) created) (simulateQ viewPost work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, viewPost, observe,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post, ih]

/-- The indexed template consumes every Get answer only through `project`: it is exactly the projected template with Get answered by the projection of the actual Get. No premise. -/
theorem program_view (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n mlSource) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post Bool) :
    simulateQ (observe created) (viewProgram created initial past first after) =
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past first after := by
  simp only [viewProgram, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program, simulateQ_bind,
    simulateQ_spec_query, observe, annotated_program_view, post_view, bind_map_left]
  rfl

/-! ## Get shadow -/

/-- A template service from a low/post handler and a stateful Get answer. -/
def withGet {σ : Type} {m : Type → Type} [Monad m]
    (other : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) (StateT σ m))
    (get : StateT σ m (RegistrationNativeKemServerState.State n mlSource)) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)) (StateT σ m)
  | .inl query => other (.inl query)
  | .inr (.inl ()) => get
  | .inr (.inr query) => other (.inr query)

/-- Two Get answers with the same projected observation give the same complete template, including archive capture, normalized reveal, first reply and adaptive post continuation. The premise concerns one Get leaf only. -/
theorem get_projection {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (other : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) (StateT σ m))
    (first second : StateT σ m (RegistrationNativeKemServerState.State n mlSource))
    (same : project created <$> first = project created <$> second)
    (initial : RegistrationNativeKemServerState.State n mlSource) (past : Archive)
    (low : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post Bool) :
    simulateQ (withGet other first) (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past low after) =
      simulateQ (withGet other second) (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past low after) := by
  rw [← program_view, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  rcases query with query | (⟨⟩ | query)
  · simp only [QueryImpl.apply_compose, observe, simulateQ_spec_query, withGet]
  · simp only [QueryImpl.apply_compose, observe, simulateQ_map, simulateQ_spec_query, withGet]
    exact same
  · simp only [QueryImpl.apply_compose, observe, simulateQ_spec_query, withGet]

/-- Get answered by rendering the current entry state with the given roots. -/
def rendered {m : Type → Type} [Monad m] (roots : Roots) :
    StateT (State n mlSource KemSK P) m (RegistrationNativeKemServerState.State n mlSource) :=
  fun before => pure (native roots before, before)

/-- The Get shadow: the template service whose Get is answered by the zero-root rendering. -/
def shadow {m : Type → Type} [Monad m]
    (other : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) (StateT (State n mlSource KemSK P) m)) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (StateT (State n mlSource KemSK P) m) :=
  withGet other (rendered zeroRoots)

/-- Answering Get with the private-root rendering or with the zero-root shadow gives the same complete template for every roots, low/post handler and continuation. No premise. -/
theorem get_shadow {m : Type → Type} [Monad m] [LawfulMonad m]
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (other : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.IndexedLow +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) (StateT (State n mlSource KemSK P) m))
    (roots : Roots) (initial : RegistrationNativeKemServerState.State n mlSource) (past : Archive)
    (low : OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Low Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post Bool) :
    simulateQ (withGet other (rendered roots)) (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past low after) =
      simulateQ (shadow other) (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past low after) := by
  apply get_projection created other
  funext before
  change (project created <$> rendered roots).run before = (project created <$> rendered zeroRoots).run before
  rw [StateT.run_map, StateT.run_map]
  show _ <$> (pure (native roots before, before) : m _) = _ <$> (pure (native zeroRoots before, before) : m _)
  rw [map_pure, map_pure]
  rfl

/-! ## The Word root trace is append-only and write-only -/

/-- A handler on a state whose last coordinate is a history list is append-only when its run on any history is its run on the empty history with that history prepended to the produced history. -/
def AppendOnly {ι : Type} {spec : OracleSpec ι} {T Q X : Type} {m : Type → Type} [Monad m]
    (impl : QueryImpl spec (StateT (T × (Q × List X)) m)) : Prop :=
  ∀ query native provider history, (impl query).run (native, (provider, history)) =
    (fun result => (result.1, (result.2.1, (result.2.2.1, history ++ result.2.2.2)))) <$>
      (impl query).run (native, (provider, []))

/-- Append-only handlers stay append-only through every adaptive program. -/
theorem appendOnly_run {ι : Type} {spec : OracleSpec ι} {T Q X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec (StateT (T × (Q × List X)) m)) (append : AppendOnly impl)
    {α : Type} (work : OracleComp spec α) (native : T) (provider : Q) (history : List X) :
    (simulateQ impl work).run (native, (provider, history)) =
      (fun result => (result.1, (result.2.1, (result.2.2.1, history ++ result.2.2.2)))) <$>
        (simulateQ impl work).run (native, (provider, [])) := by
  induction work using OracleComp.inductionOn generalizing native provider history with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [append query native provider history, bind_map_left, map_bind]
    refine bind_congr fun result => ?_
    rcases result with ⟨reply, native', provider', trace⟩
    simp only
    rw [ih reply native' provider' (history ++ trace), ih reply native' provider' trace, Functor.map_map]
    congr 1
    funext result
    simp only [List.append_assoc]

private def Frame {ι : Type} {spec : OracleSpec ι} {T Q X : Type} {m : Type → Type} [Monad m]
    (impl : QueryImpl spec (StateT (T × (Q × List X)) m)) : Prop :=
  ∀ query native provider history, (impl query).run (native, (provider, history)) =
    (fun result => (result.1, (result.2.1, (result.2.2.1, history)))) <$> (impl query).run (native, (provider, []))

section Trace
open PqxdhKemIndCca
variable {ι E : Type} {base : OracleSpec ι}

private theorem ordinary_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := mlSource) (E := E))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := mlSource) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    Frame (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed) := by
  intro query native provider history
  rcases query with query | query | query | key
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, Functor.map_map]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, Functor.map_map]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run, Functor.map_map]
  · cases exposed
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary, Bool.false_eq_true, ite_false,
        StateT.run_lift, map_bind, map_pure]
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary, ite_true,
        RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run, Functor.map_map]

private theorem implementation_frame {T Q X : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := mlSource) (E := E) (KemSK := KemSK))
      (StateT (T × (Q × List X)) ProbComp)) (frame : Frame ordinary) :
    Frame (RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation hmac ordinary) := by
  intro query native provider history
  rcases query with query | (query | selected) | selected
  · have same := frame (.inl query) native provider history
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, StateT.run] at same ⊢
    rw [same, PqxdhCorrelatedExpand.rootCoins, liftComp_map]
    rfl
  · have same := frame (.inr query) native provider history
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, StateT.run] at same ⊢
    rw [same, PqxdhCorrelatedExpand.rootCoins, liftComp_map]
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, StateT.run, Functor.map_map]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, StateT.run_pure, map_pure]

private theorem update_append
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)).Domain)
    (native native' : RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := mlSource) (P := P))
    (provider provider' : RegistrationNativeSecretWordKemProvider.State KemSK)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := mlSource) (P := P)) KemSK))
    (reply : (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)).Range query) :
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update query (native, (provider, history)) reply (native', (provider', history)) =
      ((RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update query (native, (provider, [])) reply (native', (provider', []))).1,
        ((RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update query (native, (provider, [])) reply (native', (provider', []))).2.1,
          history ++ (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update query (native, (provider, [])) reply (native', (provider', []))).2.2)) := by
  rcases query with query | (query | selected) | query
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, List.append_nil]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, List.append_nil]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
    split <;> simp
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, List.append_nil]

/-- The Word family of the indexed archival service only appends to the private root trace and never reads it, for every selected/ordinary mode. -/
theorem family_appendOnly (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := mlSource) (E := E))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := mlSource) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) :
    AppendOnly (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed) := by
  intro query native provider history
  have frame := implementation_frame setup.hmac _ (ordinary_frame setup ambient selected pairs publicKey challenge exposed)
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument, StateT.run]
  simp only [Frame, StateT.run] at frame
  rw [frame query native provider history]
  conv_rhs => rw [frame query native provider []]
  simp only [Functor.map_map]
  congr 1
  funext result
  rcases result with ⟨reply, native', provider', trace⟩
  simp only
  rw [update_append]

/-- The complete indexed archival source service only appends to the private Word root trace and never reads it. -/
theorem service_appendOnly (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := mlSource) (E := E))
      (StateT (RegistrationNativeKemServerState.State n mlSource × P) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept : Nat) :
    AppendOnly (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ordinary selected pairs publicKey
      challenge selectedAccept) := fun query =>
  appendOnly_run _ (family_appendOnly setup ordinary selected pairs publicKey challenge
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed selectedAccept query))
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word setup checks query)

/-- The private Word root trace is write-only for the indexed archival service: the reply and every other state coordinate of any adaptive run do not depend on the starting history. -/
theorem trace_write_only (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := mlSource) (E := E))
      (StateT (RegistrationNativeKemServerState.State n mlSource × P) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)) Value)
    (native : RegistrationNativeKemServerState.State n mlSource × P) (provider : RegistrationNativeSecretWordKemProvider.State KemSK)
    (history other : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)) :
    (fun result => (result.1, result.2.1, result.2.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ordinary selected pairs publicKey
        challenge selectedAccept) work).run (native, (provider, history)) =
    (fun result => (result.1, result.2.1, result.2.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ordinary selected pairs publicKey
        challenge selectedAccept) work).run (native, (provider, other)) := by
  rw [appendOnly_run _ (service_appendOnly setup checks ordinary selected pairs publicKey challenge selectedAccept) work
      native provider history,
    appendOnly_run _ (service_appendOnly setup checks ordinary selected pairs publicKey challenge selectedAccept) work
      native provider other, Functor.map_map, Functor.map_map]

/-- The result of the indexed archival service from a restored entry state does not depend on the restored root-trace history, so the entry source relation may quantify that history existentially. -/
theorem service_restore (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := mlSource) (E := E))
      (StateT (RegistrationNativeKemServerState.State n mlSource × P) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)) Value)
    (roots : Roots) (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)) (before : State n mlSource KemSK P) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ordinary selected pairs
        publicKey challenge selectedAccept) work).run (restore roots history before) =
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ordinary selected pairs
        publicKey challenge selectedAccept) work).run (restore roots [] before) := by
  simp only [restore]
  rw [appendOnly_run _ (service_appendOnly setup checks ordinary selected pairs publicKey challenge selectedAccept) work
      _ _ history, Functor.map_map]

end Trace

/-! ## Source-value dependency guards -/

#guard_full_output_values rendered excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore]
#guard_full_output_values shadow excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore]
#guard_full_output_values shadow includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, withGet]
#guard_full_output_values viewProgram includes [RegistrationNativePlatformPublicAdapterArchivalCapture.disclose, viewAnnotated, viewPost]
#guard_full_output_values observe includes [project]
#guard_full_output_values program_view includes [RegistrationNativePlatformPublicAdapterArchivalCapture.disclose]
#guard_full_output_values get_projection includes [program_view, RegistrationNativePlatformPublicAdapterArchivalCapture.disclose]
#guard_full_output_values get_shadow includes [get_projection, program_view]
#guard_full_output_values cold_start includes [cold_source]
#guard_full_output_values service_appendOnly includes [family_appendOnly, appendOnly_run]
#guard_full_output_values trace_write_only includes [service_appendOnly, appendOnly_run]
#guard_full_output_values service_restore includes [service_appendOnly, appendOnly_run]

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.parsedAccepts_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.parsedAccepts_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.fields_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.fields_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.ephemeral_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.ephemeral_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.cold_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.frontend_start_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.frontend_start_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.start_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.start_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.cold_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.cold_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.Projection' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.Projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.project_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.ViewSpec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.ViewSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.observe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.viewAnnotated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.viewAnnotated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.viewPost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.viewPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.viewProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.viewProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.program_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.withGet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.withGet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.get_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.get_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.get_shadow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.get_shadow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.AppendOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.AppendOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.appendOnly_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.appendOnly_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.family_appendOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.family_appendOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.service_appendOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.service_appendOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.trace_write_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.trace_write_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.service_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.service_restore

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordCore
/-! Generic laws for the provenance-tagged root client of the live forward-secrecy game: realization of the Root-generic client, tagged roots, provenance of client tables, and whole-stack lemmas in an arbitrary base monad.

`LiveFsHandleClient.ledger_natural` realizes the handle instance of the generic client `ledgerG` to its byte instance; it is stated for the cell-service handles only. This module restates the same law for an arbitrary root type `Root` and observation type `ObsT`: given realizations `f : Root → RatchetChain` and `g : ObsT → Obs` such that the byte selection of the last fixed reply is the realization of the generic selection (`compat`), the generic client realizes to the byte client through `tauG f g` for every adversary query (`low_realize`, `read_realize`, `ledger_realize`).

The tagged instance uses roots `RootT := RatchetChain × Option Message` (a root value and the family coordinate it came from, `none` for a literal root) and observations `ObsT := Obs × Report` (the byte observation and the report of the same Word callback); `lastOf` selects the last fixed root reply together with the coordinate of the last fixed reported entry, and `lastOf_compat` is the `compat` law for `Prod.fst`, so `tauT := tauG Prod.fst Prod.fst` realizes the tagged client to the byte client. Provenance of client tables is structural: a table update keeps an old root, takes a token root of the current view or the last observed root (`update_tags`), a captured snapshot carries a current root (`note_tags`), and reads change neither (`read_keeps`); a selected tag is a reported coordinate (`lastTag_mem`, `lastOf_tag`).

Whole-run lemmas in an arbitrary lawful base monad: `stack_lower_base` (the base-monad generic form of `LiveFsOpacityLayer.stack_lower`, whose inner service is fixed to `StateT τ ProbComp`), `stack_realize` (a realized client over a Word service whose per-query law erases to the byte Word service gives back the byte stack up to the two state projections), and `program_tracks` (a per-callback private root-query log law lifts to whole programs). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret History RecordOwner tick)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot mapSnapshot)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (Report)

variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- Answer a byte view request by the request of a Root/ObsT-generic interface and realize its reply by `f` and `g`. -/
noncomputable def tauG {Root ObsT : Type} (f : Root → RatchetChain) (g : ObsT → Obs) :
    QueryImpl (VSpec RatchetChain Obs source KemSK) (OracleComp (VSpec Root ObsT source KemSK))
  | .view => mapView f <$> (VSpec Root ObsT source KemSK).query .view
  | .low parsed query => (fun result => (result.1, g result.2)) <$> (VSpec Root ObsT source KemSK).query (.low parsed query)
  | .read transcript request => (VSpec Root ObsT source KemSK).query (.read transcript request)
  | .kem handle => (VSpec Root ObsT source KemSK).query (.kem handle)

private theorem update_map {Root : Type} (f : Root → RatchetChain) (query : Low.Domain) (reply : Low.Range query)
    (lastValue : Option Root) (tokens : Nat → Option Root) (roots : Roots Root) :
    updateG query reply (lastValue.map f) (fun handle => (tokens handle).map f) (mapRoots f roots) =
      mapRoots f (updateG query reply lastValue tokens roots) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · rename_i handle request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .serverPeer response.keyId <;>
          simp [updateG, mapRoots, mapInfo, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
            same, Option.map_map, Function.comp_def]
    · rename_i index request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .beacon index <;>
          simp [updateG, finishG, mapRoots, mapInfo, same, Option.map_map, Function.comp_def]
  · rfl

private theorem note_map {Root : Type} (f : Root → RatchetChain) (currentScope : Option Scope) (query : Low.Domain)
    (depth : Option Nat) (entries : Roster) (roots : Roots Root) (snapshots : List (Snapshot Root)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        (mapRoots f roots) (snapshots.map (mapSnapshot f)) =
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        roots snapshots).map (mapSnapshot f) := by
  cases currentScope with
  | none => rfl
  | some selected =>
    by_cases send : isSend query
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, mapRoots, mapSnapshot]
      rfl
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send]

section Realize
variable {Root ObsT : Type} (f : Root → RatchetChain) (g : ObsT → Obs) (lastOf : ObsT → Option Root)
variable (compat : ∀ obs, lastFixed (g obs) = (lastOf obs).map f)
include compat

private theorem after_realize (currentScope : Option Scope) (query : Low.Domain) (reply : Low.Range query) (obs : ObsT)
    (view : View Root) (s : StateG Root source KemSK) :
    afterLowG lastFixed currentScope query reply (g obs) (mapView f view) (projC f s) =
      projC f (afterLowG lastOf currentScope query reply obs view s) := by
  simp only [afterLowG, projC, mapView, compat, update_map, note_map]

/-- Every low callback of the generic client realizes to the byte callback (no service query is added or removed). -/
theorem low_realize (currentScope : Option Scope) (query : Low.Domain) (s : StateG Root source KemSK) :
    simulateQ (tauG f g) ((lowG lastFixed currentScope query).run (projC f s)) =
      Prod.map id (projC f) <$> (lowG lastOf currentScope query).run s := by
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    simulateQ_pure, map_bind, map_pure, tauG, bind_map_left]
  congr 1
  funext view
  congr 1
  funext result
  simp only [Prod.map_apply, id_eq, after_realize f g lastOf compat]

omit compat in
/-- Every live read of the generic client realizes to the byte read: reads carry no root value. -/
theorem read_realize (refused : Option Nat) (request : Request) (s : StateG Root source KemSK) :
    simulateQ (tauG (source := source) (KemSK := KemSK) f g) ((readG (ObsT := Obs) refused request).run (projC f s)) =
      Prod.map id (projC f) <$> (readG (ObsT := ObsT) refused request).run s := by
  simp only [readG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    map_bind, tauG]
  congr 1
  funext decided
  cases decided with
  | policy => simp [readK, projC]
  | stopped => simp [readK, projC]
  | value reply => simp [readK, projC]
  | kem handle =>
    cases handle with
    | none => simp [readK, projC]
    | some handle =>
      by_cases same : refused = some handle
      · simp [readK, projC, same]
      · simp [readK, projC, same, tauG]

/-- Every adversary query of the generic client realizes to the byte client through `tauG f g`. -/
theorem ledger_realize (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat)
    (t : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (s : StateG Root source KemSK) :
    simulateQ (tauG f g) ((ledgerG lastFixed crypto serverKid bounds refused t).run (projC f s)) =
      Prod.map id (projC f) <$> (ledgerG lastOf crypto serverKid bounds refused t).run s := by
  cases t with
  | inr request => exact read_realize f g refused request s
  | inl query =>
    have lift := OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (lowG (source := source) (KemSK := KemSK) lastOf (scopeG query s))
      ((tauG f g).mapStateTBase (lowG lastFixed (scopeG query s))) (projC f)
      (fun t s => (low_realize f g lastOf compat _ t s).symm)
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run s.ledger) s
    rw [← QueryImpl.simulateQ_mapStateTBase_run] at lift
    show simulateQ (tauG f g) ((simulateQ (lowG lastFixed (scopeG query s))
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run s.ledger)).run (projC f s) >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 })) =
      Prod.map id (projC f) <$> ((simulateQ (lowG lastOf (scopeG query s))
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run s.ledger)).run s >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 }))
    rw [simulateQ_bind, ← lift, map_bind, bind_map_left]
    simp only [simulateQ_pure, map_pure]
    rfl

end Realize

/-! ### Root and snapshot provenance of the generic client -/

/-- A generic table update keeps an old root, takes a token root, or takes the last observed root. -/
theorem update_tags {Root : Type} (query : Low.Domain) (reply : Low.Range query) (lastValue : Option Root)
    (tokens : Nat → Option Root) (roots : Roots Root) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (info : Info Root) (found : updateG query reply lastValue tokens roots owner = some info) :
    roots owner = some info ∨ (∃ handle, tokens handle = some info.root) ∨ lastValue = some info.root := by
  rcases query with ((coin | command) | refused)
  · exact Or.inl found
  · cases command
    case build handle request =>
      cases reply with
      | none => exact Or.inl found
      | some response =>
        by_cases same : owner = .serverPeer response.keyId
        · subst same
          simp only [updateG, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build, Function.update_self,
            Option.map_eq_some_iff] at found
          obtain ⟨root, held, rfl⟩ := found
          exact Or.inr (Or.inl ⟨handle, held⟩)
        · simp only [updateG, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
            Function.update_of_ne same] at found
          exact Or.inl found
    case finish index request =>
      cases reply with
      | none => exact Or.inl found
      | some response =>
        by_cases same : owner = .beacon index
        · subst same
          simp only [updateG, finishG, Function.update_self, Option.map_eq_some_iff] at found
          obtain ⟨root, held, rfl⟩ := found
          exact Or.inr (Or.inr held)
        · simp only [updateG, finishG, Function.update_of_ne same] at found
          exact Or.inl found
    all_goals exact Or.inl found
  · exact Or.inl found

/-- A captured snapshot is an old snapshot or carries the current root of some owner. -/
theorem note_tags {Root : Type} (currentScope : Option Scope) (query : Low.Domain) (depth : Option Nat)
    (entries : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster) (roots : Roots Root)
    (snapshots : List (Snapshot Root)) (snapshot : Snapshot Root)
    (inside : snapshot ∈ RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth
      entries roots snapshots) :
    snapshot ∈ snapshots ∨ ∃ owner, snapshot.origin = roots owner := by
  cases currentScope with
  | none => exact Or.inl inside
  | some selected =>
    by_cases send : isSend query
    · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, ↓reduceIte,
        List.mem_append, List.mem_singleton] at inside
      rcases inside with old | rfl
      · exact Or.inl old
      · exact Or.inr ⟨_, rfl⟩
    · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, Bool.false_eq_true,
        ↓reduceIte] at inside
      exact Or.inl inside

/-- A live read changes neither the client roots nor the snapshots. -/
theorem read_keeps {Root ObsT : Type} (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (s : StateG Root source KemSK) (y) (hy : y ∈ support ((readG (ObsT := ObsT) refused request).run s)) :
    y.2.roots = s.roots ∧ y.2.snapshots = s.snapshots := by
  simp only [readG, StateT.run, mem_support_bind_iff] at hy
  obtain ⟨decided, -, hy⟩ := hy
  cases decided with
  | policy => simp only [readK, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl⟩
  | stopped => simp only [readK, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl⟩
  | value reply => simp only [readK, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl⟩
  | kem handle =>
    simp only [readK] at hy
    cases handle with
    | none =>
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨rfl, rfl⟩
    | some handle =>
      dsimp only at hy
      by_cases same : refused = some handle
      · rw [ite_eq_left same] at hy
        simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right same, mem_support_bind_iff] at hy
        obtain ⟨reply, -, hy⟩ := hy
        rw [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨rfl, rfl⟩

/-! ### Tagged roots and tagged observations -/

/-- A tagged root: the root value and the family coordinate it came from. -/
abbrev RootT := RatchetChain × Option Message

/-- A tagged low observation: the byte observation and the report of the same callback. -/
abbrev ObsT := Obs × Report

/-- The coordinate of the last fixed reported entry (the tag of the last fixed root reply). -/
def lastTag (reported : Report) : Option Message :=
  reported.foldl (fun previous entry => match entry.1 with
    | .None => previous
    | .Some _ => entry.2) none

/-- The last fixed root reply with its tag. -/
def lastOf (obs : ObsT) : Option RootT := (lastFixed obs.1).map fun root => (root, lastTag obs.2)

/-- The byte selection of the last fixed reply is the realization of the tagged selection. -/
theorem lastOf_compat (obs : ObsT) : lastFixed obs.1 = (lastOf obs).map Prod.fst := by
  simp [lastOf, Option.map_map, Function.comp_def]

private theorem fold_mem (reported : Report) (initial : Option Message) (m : Message)
    (tagged : reported.foldl (fun previous entry => match entry.1 with
      | .None => previous
      | .Some _ => entry.2) initial = some m) :
    initial = some m ∨ ∃ bytes, (bytes, some m) ∈ reported := by
  induction reported generalizing initial with
  | nil => exact Or.inl tagged
  | cons entry rest ih =>
    rcases ih _ tagged with first | later
    · obtain ⟨bytes, coordinate⟩ := entry
      cases bytes with
      | none => exact Or.inl first
      | some value =>
        have same : coordinate = some m := first
        subst same
        exact Or.inr ⟨some value, by simp⟩
    · obtain ⟨bytes, inside⟩ := later
      exact Or.inr ⟨bytes, List.mem_cons_of_mem _ inside⟩

/-- A tag selected from a report is a reported coordinate of that report. -/
theorem lastTag_mem (reported : Report) (m : Message) (tagged : lastTag reported = some m) :
    ∃ bytes, (bytes, some m) ∈ reported := by
  rcases fold_mem reported none m tagged with absurd | found
  · cases absurd
  · exact found

/-- Tag every token root of a byte view with the current ghost token tag. -/
def tagView (tags : Nat → Option Message) (view : View RatchetChain) : View RootT :=
  ⟨view.parsed, view.depth, view.roster, fun handle => (view.tokens handle).map fun root => (root, tags handle)⟩

theorem mapView_tag (tags : Nat → Option Message) (view : View RatchetChain) : mapView Prod.fst (tagView tags view) = view := by
  obtain ⟨parsed, depth, roster, tokens⟩ := view
  simp only [mapView, tagView, View.mk.injEq, true_and]
  funext handle
  cases tokens handle <;> rfl


/-- A selected tagged root carries the selected tag of the report. -/
theorem lastOf_tag (obs : ObsT) (value : RootT) (found : lastOf obs = some value) : value.2 = lastTag obs.2 := by
  unfold lastOf at found
  cases held : RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed obs.1 with
  | none => simp [held] at found
  | some root =>
    simp only [held, Option.map_some, Option.some.injEq] at found
    subst found
    rfl

/-- The tagged realization of byte view requests. -/
noncomputable abbrev tauT : QueryImpl (VSpec RatchetChain Obs source KemSK) (OracleComp (VSpec RootT ObsT source KemSK)) :=
  tauG Prod.fst Prod.fst

/-! ### Private root-query logging -/

/-- Generic log tracking: if every callback logs exactly the change of a label projection `L`, so does every program. -/
theorem program_tracks {ι S α : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT S (OracleComp RootSpec)))
    (L : S → List Message)
    (step : ∀ q s, (simulateQ handler ((impl q).run s)).run (L s) = (fun r => (r, L r.2)) <$> (impl q).run s)
    (work : OracleComp spec α) (s : S) :
    (simulateQ handler ((simulateQ impl work).run s)).run (L s) = (fun r => (r, L r.2)) <$> (simulateQ impl work).run s := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value => simp [StateT.run_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
    rw [step query s, bind_map_left, map_bind]
    exact bind_congr fun result => ih result.1 result.2

/-- Log tracking is preserved by a map that keeps the tracked label projection. -/
theorem map_tracks {α β S S' : Type} (f : α × S → β × S') (L : S → List Message) (L' : S' → List Message)
    (keep : ∀ z, L' (f z).2 = L z.2) (x : OracleComp RootSpec (α × S)) (l : List Message)
    (tracks : (simulateQ handler x).run l = (fun r => (r, L r.2)) <$> x) :
    (simulateQ handler (f <$> x)).run l = (fun r => (r, L' r.2)) <$> (f <$> x) := by
  rw [simulateQ_map, StateT.run_map, tracks, Functor.map_map, Functor.map_map]
  congr 1
  funext z
  simp [keep]

/-! ### Whole stacks in an arbitrary lawful base monad -/

section Stacks
variable {ιA ιB ιB' : Type} {A : OracleSpec ιA} {B : OracleSpec ιB} {B' : OracleSpec ιB'} {m : Type → Type}
variable [Monad m] [LawfulMonad m]

/-- `LiveFsOpacityLayer.stack_lower` over an inner service in any lawful base monad: a literal client that is, per query and up to `proj`, the lowered generic client gives the generic stack over the lowered inner service. -/
theorem stack_lower_base {σ σ' τ : Type} (clientLit : QueryImpl A (StateT σ (OracleComp B)))
    (clientG : QueryImpl A (StateT σ' (OracleComp B'))) (lower : QueryImpl B' (OracleComp B)) (proj : σ → σ')
    (law : ∀ t s, Prod.map id proj <$> (clientLit t).run s = simulateQ lower ((clientG t).run (proj s)))
    (inner : QueryImpl B (StateT τ m)) {α : Type} (oa : OracleComp A α) (s : σ) (x : τ) :
    Prod.map id (Prod.map proj id) <$> (simulateQ (stack clientLit inner) oa).run (s, x) =
      (simulateQ (stack clientG (fun q => simulateQ inner (lower q))) oa).run (proj s, x) := by
  have step : ∀ t (z : σ × τ), Prod.map id (Prod.map proj id) <$> (stack clientLit inner t).run z =
      (stack clientG (fun q => simulateQ inner (lower q)) t).run (Prod.map proj id z) := by
    intro t z
    obtain ⟨s, x⟩ := z
    rw [stack_apply, Prod.map_apply, id_eq, stack_apply]
    have composed : simulateQ (fun q => simulateQ inner (lower q)) ((clientG t).run (proj s)) =
        simulateQ inner (simulateQ lower ((clientG t).run (proj s))) := by
      rw [← QueryImpl.simulateQ_compose]
      rfl
    rw [composed, ← law t s, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
    rfl
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq (stack clientLit inner)
    (stack clientG (fun q => simulateQ inner (lower q))) (Prod.map proj id) step oa (s, x)

/-- A realized client over a Word service whose per-query law erases to the byte Word service gives back the byte stack, up to the client projection `projC` and the Word projection `projW` (no invariant, no premise beyond the two per-query laws). -/
theorem stack_realize {σ σ' τ τ' : Type} (clientB : QueryImpl A (StateT σ (OracleComp B)))
    (clientT : QueryImpl A (StateT σ' (OracleComp B'))) (realize : QueryImpl B (OracleComp B')) (projClient : σ' → σ)
    (natural : ∀ t s, simulateQ realize ((clientB t).run (projClient s)) = Prod.map id projClient <$> (clientT t).run s)
    (wordB : QueryImpl B (StateT τ m)) (wordT : QueryImpl B' (StateT τ' m)) (projWord : τ' → τ)
    (word : ∀ q s, Prod.map id projWord <$> (simulateQ wordT (realize q)).run s = (wordB q).run (projWord s))
    {α : Type} (oa : OracleComp A α) (s : σ') (x : τ') :
    Prod.map id (Prod.map projClient projWord) <$> (simulateQ (stack clientT wordT) oa).run (s, x) =
      (simulateQ (stack clientB wordB) oa).run (projClient s, projWord x) := by
  have step : ∀ t (z : σ' × τ'), Prod.map id (Prod.map projClient projWord) <$> (stack clientT wordT t).run z =
      (stack clientB wordB t).run (Prod.map projClient projWord z) := by
    intro t z
    obtain ⟨sc, sw⟩ := z
    rw [stack_apply, Prod.map_apply, stack_apply]
    have lift := OracleComp.map_run_simulateQ_eq_of_query_map_eq (fun q => simulateQ wordT (realize q)) wordB projWord
      word ((clientB t).run (projClient sc)) sw
    have composed : simulateQ (fun q => simulateQ wordT (realize q)) ((clientB t).run (projClient sc)) =
        simulateQ wordT (simulateQ realize ((clientB t).run (projClient sc))) := by
      rw [← QueryImpl.simulateQ_compose]
      rfl
    rw [composed, natural t sc, simulateQ_map, StateT.run_map] at lift
    rw [← lift, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq (stack clientT wordT) (stack clientB wordB)
    (Prod.map projClient projWord) step oa (s, x)

end Stacks

#guard_full_output_values ledger_realize includes [low_realize, read_realize]
#guard_full_output_values stack_lower_base includes [OracleComp.map_run_simulateQ_eq_of_query_map_eq]
#guard_full_output_values stack_realize includes [OracleComp.map_run_simulateQ_eq_of_query_map_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.low_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.low_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.read_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.read_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ledger_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ledger_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.update_tags' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.update_tags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.note_tags' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.note_tags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.read_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.read_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.RootT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.RootT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ObsT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ObsT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf_compat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf_compat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.mapView_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.mapView_tag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf_tag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.program_tracks' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.program_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.map_tracks' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.map_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_lower_base' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_lower_base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_realize' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_realize

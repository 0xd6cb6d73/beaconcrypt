-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRootDerivationHybrid
/-! Executable entry-valued presence leaf and its exact coupling to the private root-reference memo.

`receive` answers a root-reference presence query on the root-free entry state: refused requests keep the state, literal requests and cached atom coordinates are answered locally from `lookup`, and an atom miss issues exactly one value request at the actual Message coordinate of the reference. Under the real entry service `realImpl` (the service of `RootDerivationHybrid.real`, equal to hybrid 0), started from the entry-table image of the private root cache, `receive_real` shows that the executable leaf is the exact image of the actual private memo leaf `RootReferenceMemoSource.source`; the only state premise is the cache-graph coupling, and no Key, Message, root or output injectivity is used. `receive_wellFormed` preserves the A-FA-12b invariant on every supported memo result, and `receive_bound` shows at most one value request.

`handler` lifts the leaf to the whole agreement driver interface, with an arbitrary interpreter of the remaining driver queries. `handler_real` proves that the entry driver run is the image of the actual memo driver run `RootReferenceDriverMemo.handler`, given a per-query frame law `OtherFrame` for the remaining queries relative to a lens on the root-free remainder of the entry state; the frame law is an internal premise of this generic lemma, to be discharged for the concrete interpreters by later work packages. The entry poststate is computed from the memo poststate: the lens writes back the remainder, the entry table is the image of the final root cache, and the in-flight list gains exactly the keys newly recorded by the memo. `handler_wellFormed` derives the invariant on every supported memo result, and `handler_bound` bounds the value requests by the presence leaves reached. The Word root-trace history is not part of this stage. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo
open PqxdhSecretInputKdf (HmacSha512 RootOutput extract expandRoot)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output fromRoot)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (request key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State Entries lookup remember WellFormed Coupled)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- Entry oracle: coins and value requests at 128-byte Message coordinates answered in the complete 108-byte Output. -/
abbrev EntrySpec := RegistrationNativePlatformPublicAdapterRootDerivationHybrid.Spec Output

/-- Executable presence leaf. Refusals keep the state; hits and literals compute locally; an atom miss issues one value request. -/
noncomputable def receive (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)) := fun selected before =>
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) then
    match lookup source hmac before.entries (key selected.1 selected.2) with
    | some output => pure (true, remember (key selected.1 selected.2) output before)
    | none => (fun output => (true, remember (key selected.1 selected.2) output before)) <$>
        (EntrySpec.query (.inr (message (key selected.1 selected.2))) : OracleComp EntrySpec Output)
  else pure (false, before)

/-- Entry image of a private root cache. -/
def image (source : FixedHkdfSha512NoSaltSource) (cache : RootOracle.QueryCache) : Entries :=
  fun coordinate => (cache coordinate).map (fromRoot source)

/-- Entry-table image of the private root cache, as the table of the entry service. -/
def table (source : FixedHkdfSha512NoSaltSource) (cache : RootOracle.QueryCache) :
    (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache :=
  OracleSpec.QueryCache.ofFn (image source cache)

/-- Real entry service of `RootDerivationHybrid.real` (hybrid 0): every fresh coordinate receives `fromRoot` of a fresh uniform root. -/
noncomputable def realImpl (source : FixedHkdfSha512NoSaltSource) :
    QueryImpl EntrySpec (StateT (PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) ProbComp) :=
  PqxdhRegistrationJointKemSecondEntry.indexedImpl (fun _ => fromRoot source <$> ($ᵗ RootOutput))

/-- Entry state after the actual memo step. -/
def settled (source : FixedHkdfSha512NoSaltSource)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) : State n mlSource KemSK P :=
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) then
    remember (key selected.1 selected.2)
      (fromRoot source (RegistrationBoundSource.rootValue (memo.roots (key selected.1 selected.2)))) before
  else before

/-- The real entry service is the service of the hybrid-0 game of the root-derivation hybrid. -/
theorem real_eq (source : FixedHkdfSha512NoSaltSource) (client : OracleComp EntrySpec Bool) :
    RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid (fromRoot source) client 0 =
      (simulateQ (realImpl source) client).run' (∅, 0) :=
  RegistrationNativePlatformPublicAdapterRootDerivationHybrid.hybrid_zero (fromRoot source) client

/-- The empty root cache has the empty entry table, so the hybrid starts at the image of the cold memo. -/
theorem table_empty (source : FixedHkdfSha512NoSaltSource) : table source ∅ = ∅ := rfl

/-- Cache-graph coupling is equality with the entry image. -/
theorem coupled_iff (source : FixedHkdfSha512NoSaltSource) (cache : RootOracle.QueryCache) (entries : Entries) :
    Coupled source cache entries ↔ entries = image source cache :=
  ⟨fun coupled => funext coupled, fun same coordinate => congrFun same coordinate⟩

private theorem rootValue_rootArray (value : RootOutput) :
    RegistrationBoundSource.rootValue (PqxdhRootTableInitialization.rootArray value) = value := by
  simp [RegistrationBoundSource.rootValue, PqxdhRootTableInitialization.rootArray_bytes]

private theorem table_cacheQuery (source : FixedHkdfSha512NoSaltSource) (cache : RootOracle.QueryCache)
    (point : PqxdhCorrelatedExtractFamily.Message) (value : RootOutput) :
    table source (cache.cacheQuery point value) = (table source cache).cacheQuery point (fromRoot source value) := by
  ext coordinate
  by_cases same : coordinate = point
  · subst coordinate
    simp [table, image]
  · simp [table, image, same]

/-- The admitted branch of the leaf is the image of the actual root service on the coupled cache. -/
private theorem admitted_real (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512) (selected : Key)
    (cache : RootOracle.QueryCache) (before : State n mlSource KemSK P) (count : ℕ)
    (coupled : Coupled source cache before.entries) :
    Prod.map (id : Bool × State n mlSource KemSK P → _)
        (Prod.fst : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output → _) <$>
      ((simulateQ (realImpl source)
      (match lookup source hmac before.entries selected with
        | some output => (pure (true, remember selected output before) : OracleComp EntrySpec (Bool × State n mlSource KemSK P))
        | none => (fun output => (true, remember selected output before)) <$>
            (EntrySpec.query (.inr (message selected)) : OracleComp EntrySpec Output))).run (table source cache, count) :
        ProbComp ((Bool × State n mlSource KemSK P) ×
          PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)) =
      (fun result => ((true, remember selected (fromRoot source (RegistrationBoundSource.rootValue result.1)) before),
        table source result.2)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac selected).run cache := by
  cases kind : selected.word with
  | literal value =>
    have found : lookup source hmac before.entries selected =
        some (fromRoot source (expandRoot hmac (extract hmac (selected.head.toList ++ value.toList)))) := by
      simp only [lookup, kind]
    rw [found]
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root, kind,
      StateT.run_pure, simulateQ_pure, map_pure, Prod.map, id_eq, rootValue_rootArray]
  | atom =>
    cases cached : cache (message selected) with
    | some root =>
      have found : lookup source hmac before.entries selected = some (fromRoot source root) := by
        simp only [lookup, kind, coupled (message selected), cached, Option.map_some]
      rw [found, RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_hit hmac selected kind
        cache root cached]
      simp only [StateT.run_pure, simulateQ_pure, map_pure, Prod.map, id_eq, rootValue_rootArray]
    | none =>
      have found : lookup source hmac before.entries selected = none := by
        simp only [lookup, kind, coupled (message selected), cached, Option.map_none]
      have missing : (table source cache) (message selected) = none := by
        simp only [table, image, OracleSpec.QueryCache.ofFn_apply, cached, Option.map_none]
      rw [found, RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_miss hmac selected kind
        cache cached]
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, realImpl]
      rw [PqxdhRegistrationJointKemSecondEntry.indexed_miss _ _ _ missing]
      simp only [map_bind, map_pure, bind_map_left, Prod.map, id_eq, rootValue_rootArray, table_cacheQuery]

/-- Main leaf coupling: from a coupled pair, the executable leaf under the real entry service is the exact image of the actual private memo leaf, with the counter projected away. -/
theorem receive_real (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (count : ℕ)
    (coupled : Coupled source memo.cache before.entries) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source) ((receive source hmac selected).run before)).run
        (table source memo.cache, count) =
      (fun result => ((result.1, settled source selected result.2 before), table source result.2.cache)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run memo := by
  unfold receive settled RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source
  simp only [StateT.run]
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · simp only [admitted, ite_true]
    refine (admitted_real source hmac (key selected.1 selected.2) memo.cache before count coupled).trans ?_
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step, StateT.run,
      Functor.map_map, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated,
      Function.update_self]
  · simp only [admitted, ite_false, simulateQ_pure]
    change Prod.map id Prod.fst <$> (pure ((false, before), (table source memo.cache, count)) : ProbComp _) = _
    simp only [map_pure, Prod.map, id_eq]


private theorem source_support (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (result : Bool × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run memo)) :
    (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) ∧
      ∃ actual, actual ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac
          (key selected.1 selected.2)).run memo.cache) ∧
        result = (true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated memo
          (key selected.1 selected.2) actual)) ∨
    (¬RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) ∧
      result = (false, memo)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source at supported
  simp only [StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · simp only [admitted, ite_true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step,
      StateT.run, Functor.map_map, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    exact Or.inl ⟨admitted, actual, called, same.symm⟩
  · simp only [admitted, ite_false, mem_support_pure_iff] at supported
    exact Or.inr ⟨admitted, supported⟩

private theorem updated_roots (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (selected : Key)
    (actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.RootValue × RootOracle.QueryCache) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated memo selected actual).roots selected =
      actual.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated, Function.update_self]

/-- Every supported actual memo result preserves the entry invariant at the settled entry state. -/
theorem receive_wellFormed (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P)
    (result : Bool × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run memo)) :
    WellFormed source hmac result.2 (settled source selected result.2 before) := by
  rcases source_support hmac selected memo result supported with ⟨admitted, actual, called, rfl⟩ | ⟨refused, rfl⟩
  · show WellFormed source hmac _ (if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (request selected.1) then _ else _)
    rw [ite_eq_left_of_eq_true _ _ (eq_true admitted), updated_roots]
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_wellFormed
      source hmac _ memo before actual prior called
  · show WellFormed source hmac _ (if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (request selected.1) then _ else _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false refused)]
    exact prior

/-- One presence leaf issues at most one value request, including refusals, literals, hits and misses. -/
theorem receive_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) :
    ((receive source hmac selected).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 1 := by
  unfold receive
  simp only [StateT.run]
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · simp only [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      intro _
      exact Nat.one_pos
  · exact isQueryBoundP_pure _ _ _

/-- A refused request returns the original false reply and keeps the entry state. -/
theorem receive_refused (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P)
    (refused : ¬RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)) :
    (receive source hmac selected).run before = pure (false, before) := by
  unfold receive
  simp only [StateT.run, refused, ite_false]

/-- An admitted request with a locally available entry (a literal or a cached atom coordinate) is answered without any query. -/
theorem receive_hit (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (output : Output)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1))
    (found : lookup source hmac before.entries (key selected.1 selected.2) = some output) :
    (receive source hmac selected).run before = pure (true, remember (key selected.1 selected.2) output before) := by
  unfold receive
  simp only [StateT.run, admitted, ite_true, found]

/-- An admitted literal request computes its entry from the public literal bytes, without any query. -/
theorem receive_literal (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (value : PqxdhKemIndCca.MlKemSharedSecret)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1))
    (kind : (key selected.1 selected.2).word = .literal value) :
    (receive source hmac selected).run before = pure (true, remember (key selected.1 selected.2)
      (fromRoot source (expandRoot hmac (extract hmac ((key selected.1 selected.2).head.toList ++ value.toList))))
      before) :=
  receive_hit source hmac selected before _ admitted (by simp only [lookup, kind])

/-- An admitted atom request without an entry issues exactly one value request at its Message coordinate. -/
theorem receive_miss (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1))
    (missing : lookup source hmac before.entries (key selected.1 selected.2) = none) :
    (receive source hmac selected).run before =
      (fun output => (true, remember (key selected.1 selected.2) output before)) <$>
        (EntrySpec.query (.inr (message (key selected.1 selected.2))) : OracleComp EntrySpec Output) := by
  unfold receive
  simp only [StateT.run, admitted, ite_true, missing]

/-- Refusals, literals and cached hits issue no value request. -/
theorem receive_quiet (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P)
    (quiet : ¬RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) ∨
      ∃ output, lookup source hmac before.entries (key selected.1 selected.2) = some output) :
    ((receive source hmac selected).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · obtain ⟨output, found⟩ := quiet.resolve_left (not_not_intro admitted)
    rw [receive_hit source hmac selected before output admitted found]
    exact isQueryBoundP_pure _ _ _
  · rw [receive_refused source hmac selected before admitted]
    exact isQueryBoundP_pure _ _ _

/-- Exact sharing: after an atom entry is remembered, every atom key with the same Message coordinate reads that same entry, so its leaf is a hit; no Key injectivity is used. -/
theorem remember_alias (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (before : State n mlSource KemSK P) (left right : Key) (output : Output)
    (leftAtom : left.word = .atom) (rightAtom : right.word = .atom) (same : message left = message right) :
    lookup source hmac (remember left output before).entries right = some output := by
  simp only [lookup, remember, leftAtom, rightAtom, same, Function.update_self]

/-! ### Driver lift -/

/-- Entry driver lift: presence queries use the executable leaf, every other driver query its given interpreter. -/
noncomputable def handler (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))
  | .inl selected => receive source hmac selected
  | .inr query => other query

/-- The root-free remainder of the entry state: everything except the entry table and the in-flight references. -/
structure Rest (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) where
  front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
  world : RegistrationServerRootCompiler.Local n
  beacons : RegistrationNativeBeaconFrontend.State mlSource
  parsedAccepts : Nat
  platform : P
  provider : RegistrationNativeSecretWordKemProvider.State KemSK

/-- The remainder of an entry state. -/
def rest (before : State n mlSource KemSK P) : Rest n mlSource KemSK P :=
  ⟨before.front, before.world, before.beacons, before.parsedAccepts, before.platform, before.provider⟩

/-- An entry state from a remainder, an entry table and an in-flight list. -/
def assemble (part : Rest n mlSource KemSK P) (entries : Entries) (inFlight : List Key) : State n mlSource KemSK P :=
  ⟨part.front, part.world, part.beacons, part.parsedAccepts, part.platform, part.provider, entries, inFlight⟩

/-- A very-well-behaved lens from the remainder of the entry state to the state of a memo-side interpreter. -/
structure Lens (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P S : Type) where
  view : Rest n mlSource KemSK P → S
  put : Rest n mlSource KemSK P → S → Rest n mlSource KemSK P
  view_put : ∀ part value, view (put part value) = value
  put_view : ∀ part, put part (view part) = part
  put_put : ∀ part value value', put (put part value) value' = put part value'

variable {S : Type}

/-- The memo-side interpreter state seen through the lens. -/
def enter (lens : Lens n mlSource KemSK P S) (before : State n mlSource KemSK P) : S := lens.view (rest before)

/-- Write a memo-side interpreter state back through the lens, keeping the entry table and the in-flight list. -/
def leave (lens : Lens n mlSource KemSK P S) (before : State n mlSource KemSK P) (value : S) : State n mlSource KemSK P :=
  assemble (lens.put (rest before) value) before.entries before.inFlight

/-- Per-query frame law for the non-presence driver queries: under the real entry service (counter projected) the entry interpreter is the image of the memo-side interpreter through the lens, and leaves the entry table unchanged. This is an internal premise of the generic driver lemma; later work packages discharge it for the actual interpreters. -/
def OtherFrame (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp)) : Prop :=
  ∀ query before (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) count,
    Prod.map (id : _ → RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n mlSource KemSK P)
        (Prod.fst : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output → _) <$>
      (simulateQ (realImpl source) ((other query).run before)).run (cache, count) =
      (fun result => ((result.1, leave lens before result.2), cache)) <$> (other' query).run (enter lens before)

/-- The keys recorded after an old reference list, when the new list extends it. -/
def newKeys (old new : List Key) : List Key := new.take (new.length - old.length)

/-- Entry state determined by a memo-side state reached from `memo`: remainder written through the lens, entry table the image of the reached root cache, and the newly recorded keys added in flight. -/
def glue (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S) (before : State n mlSource KemSK P)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) : State n mlSource KemSK P :=
  assemble (lens.put (rest before) after.2) (image source after.1.cache) (newKeys memo.used after.1.used ++ before.inFlight)

private theorem assemble_rest (before : State n mlSource KemSK P) :
    assemble (rest before) before.entries before.inFlight = before := by
  cases before
  rfl

/-- The keys recorded on top of an old list are exactly the added prefix. -/
theorem newKeys_append (old fresh : List Key) : newKeys old (fresh ++ old) = fresh := by
  simp [newKeys]

/-- A glued entry state is coupled to the reached root cache, so glued states compose with further coupled steps. -/
theorem glue_coupled (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) :
    Coupled source after.1.cache (glue source lens before memo after).entries := fun _ => rfl

/-- The in-flight list of a glued entry state: the keys newly recorded by the memo before the original in-flight list. -/
theorem glue_inFlight (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) :
    (glue source lens before memo after).inFlight = newKeys memo.used after.1.used ++ before.inFlight := rfl

/-- The remainder of a glued entry state is the lens write-back of the memo-side interpreter state. -/
theorem glue_rest (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) :
    rest (glue source lens before memo after) = lens.put (rest before) after.2 := rfl

private theorem glue_self (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (coupled : Coupled source memo.cache before.entries) :
    glue source lens before memo (memo, enter lens before) = before := by
  have empty : newKeys memo.used memo.used = [] := newKeys_append memo.used []
  have same : image source memo.cache = before.entries := ((coupled_iff source memo.cache before.entries).mp coupled).symm
  simp only [glue, enter, lens.put_view, empty, List.nil_append, same]
  exact assemble_rest before

private theorem enter_glue (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) :
    enter lens (glue source lens before memo after) = after.2 :=
  lens.view_put (rest before) after.2

private theorem leave_glue (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) (value : S) :
    leave lens (glue source lens before memo after) value = glue source lens before memo (after.1, value) := by
  simp only [leave, glue]
  change assemble (lens.put (lens.put (rest before) after.2) value) _ _ = _
  rw [lens.put_put]
  rfl

/-- The settled entry state of an actual memo step from a glued state is the glued state of the memo result. -/
private theorem settled_glue (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S)
    (fresh : List Key) (grown : current.1.used = fresh ++ memo.used)
    (result : Bool × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run current.1)) :
    settled source selected result.2 (glue source lens before memo current) =
      glue source lens before memo (result.2, current.2) := by
  rcases source_support hmac selected current.1 result supported with ⟨admitted, actual, called, rfl⟩ | ⟨refused, rfl⟩
  · show (if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
      then _ else _) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true admitted), updated_roots]
    have coupled := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_coupled
      source hmac (key selected.1 selected.2) current.1.cache (glue source lens before memo current) actual
      (fun _ => rfl) called
    have entries := (coupled_iff source _ _).mp coupled
    have keys : newKeys memo.used (key selected.1 selected.2 :: current.1.used) =
        key selected.1 selected.2 :: newKeys memo.used current.1.used := by
      rw [grown, newKeys_append, ← List.cons_append, newKeys_append]
    change assemble _ (remember (key selected.1 selected.2)
        (fromRoot source (RegistrationBoundSource.rootValue actual.1)) (glue source lens before memo current)).entries
        (key selected.1 selected.2 :: (newKeys memo.used current.1.used ++ before.inFlight)) = assemble _ _ _
    rw [entries]
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated, keys, List.cons_append]
  · show (if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
      then _ else _) = _
    exact ite_eq_right_of_eq_false _ _ (eq_false refused)

/-! #### Counter-free real service and flattening -/

private noncomputable def cachedImpl (source : FixedHkdfSha512NoSaltSource) :
    QueryImpl EntrySpec (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp) +
    (fun point => StateT.mk fun cache => match cache point with
      | some answer => Pure.pure (answer, cache)
      | none => do
          let answer ← fromRoot source <$> ($ᵗ RootOutput)
          Pure.pure (answer, cache.cacheQuery point answer) :
      QueryImpl (PqxdhCorrelatedExtractFamily.Message →ₒ Output)
        (StateT (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache ProbComp))

private theorem real_step (source : FixedHkdfSha512NoSaltSource) (query : EntrySpec.Domain)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    Prod.map id Prod.fst <$> (realImpl source query).run state = (cachedImpl source query).run state.1 := by
  rcases query with coin | point
  · rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_coin]
    simp [cachedImpl]
  · cases hit : state.1 point with
    | some answer =>
      rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_hit _ _ _ answer hit]
      simp [cachedImpl, hit]
    | none =>
      rw [realImpl, PqxdhRegistrationJointKemSecondEntry.indexed_miss _ _ _ hit]
      simp [cachedImpl, hit]

private theorem real_cached {α : Type} (source : FixedHkdfSha512NoSaltSource) (work : OracleComp EntrySpec α)
    (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) (count : ℕ) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source) work).run (cache, count) =
      (simulateQ (cachedImpl source) work).run cache :=
  map_run_simulateQ_eq_of_query_map_eq (realImpl source) (cachedImpl source) Prod.fst
    (fun query state => real_step source query state) work (cache, count)

private def flat {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ τ : Type}
    (outer : QueryImpl spec₂ (StateT τ ProbComp)) (inner : QueryImpl spec₁ (StateT σ (OracleComp spec₂))) :
    QueryImpl spec₁ (StateT (σ × τ) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$> (simulateQ outer ((inner query).run before.1)).run before.2

private theorem flat_run {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ τ α : Type}
    (outer : QueryImpl spec₂ (StateT τ ProbComp)) (inner : QueryImpl spec₁ (StateT σ (OracleComp spec₂)))
    (work : OracleComp spec₁ α) (first : σ) (second : τ) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$> (simulateQ outer ((simulateQ inner work).run first)).run second =
      (simulateQ (flat outer inner) work).run (first, second) := by
  induction work using OracleComp.inductionOn generalizing first second with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    change _ = ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ outer ((inner query).run first)).run second) >>= _
    rw [bind_map_left]
    exact bind_congr fun reply => ih reply.1.1 reply.1.2 reply.2

private theorem map_congr_support {α β : Type} (work : ProbComp α) (left right : α → β)
    (same : ∀ value ∈ support work, left value = right value) : left <$> work = right <$> work := by
  simp only [map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support work fun value found => by simp only [Function.comp_apply, same value found]

private theorem receive_cached (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (coupled : Coupled source memo.cache before.entries) :
    (simulateQ (cachedImpl source) ((receive source hmac selected).run before)).run (table source memo.cache) =
      (fun result => ((result.1, settled source selected result.2 before), table source result.2.cache)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run memo := by
  rw [← real_cached source _ _ 0]
  exact receive_real source hmac selected memo before 0 coupled

private theorem frame_cached (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (frame : OtherFrame source lens other other')
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n mlSource KemSK P) (cache : (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache) :
    (simulateQ (cachedImpl source) ((other query).run before)).run cache =
      (fun result => ((result.1, leave lens before result.2), cache)) <$> (other' query).run (enter lens before) := by
  rw [← real_cached source _ _ 0]
  exact frame query before cache 0

private def project (source : FixedHkdfSha512NoSaltSource) (lens : Lens n mlSource KemSK P S)
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) :
    State n mlSource KemSK P × (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache :=
  (glue source lens before memo after, table source after.1.cache)

private def Extends (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S) : Prop :=
  ∃ fresh, after.1.used = fresh ++ memo.used

private theorem extends_step (hmac : HmacSha512)
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S)
    (prior : Extends memo current)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other' query).run current)) :
    Extends memo result.2 := by
  obtain ⟨fresh, grown⟩ := prior
  cases query with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run,
      support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    rcases source_support hmac selected current.1 actual called with ⟨_, root, _, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨key selected.1 selected.2 :: fresh, by
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated, grown,
          List.cons_append]⟩
    · exact ⟨fresh, grown⟩
  | inr old =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run,
      support_map] at supported
    obtain ⟨actual, _called, rfl⟩ := supported
    exact ⟨fresh, grown⟩

private theorem project_step (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (lens : Lens n mlSource KemSK P S)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (frame : OtherFrame source lens other other')
    (before : State n mlSource KemSK P) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S)
    (prior : Extends memo current) :
    Prod.map id (project source lens before memo) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other' query).run current =
      (flat (cachedImpl source) (handler source hmac other) query).run (project source lens before memo current) := by
  obtain ⟨fresh, grown⟩ := prior
  cases query with
  | inl selected =>
    change _ = (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (cachedImpl source) ((receive source hmac selected).run (glue source lens before memo current))).run
        (table source current.1.cache)
    rw [receive_cached source hmac selected current.1 _ (fun _ => rfl)]
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run,
      Functor.map_map]
    exact map_congr_support _ _ _ fun result found => by
      simp only [Prod.map, id_eq, project,
        settled_glue source hmac lens before memo selected current fresh grown result found]
  | inr old =>
    change _ = (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (cachedImpl source) ((other old).run (glue source lens before memo current))).run
        (table source current.1.cache)
    rw [frame_cached source lens other other' frame old _ _, enter_glue]
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run,
      Functor.map_map, leave_glue]
    rfl

/-- Generic driver coupling: under the real entry service from a coupled state, the entry driver run is the exact image of the actual memo driver run; the entry poststate is the glued state of the memo poststate. -/
theorem handler_real {α : Type} (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (lens : Lens n mlSource KemSK P S)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (frame : OtherFrame source lens other other')
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (count : ℕ)
    (coupled : Coupled source memo.cache before.entries) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source) ((simulateQ (handler source hmac other) work).run before)).run
        (table source memo.cache, count) =
      (fun result => ((result.1, glue source lens before memo result.2), table source result.2.1.cache)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other') work).run
          (memo, enter lens before) := by
  rw [real_cached]
  have flattened := flat_run (cachedImpl source) (handler source hmac other) work before (table source memo.cache)
  have start : project source lens before memo (memo, enter lens before) = (before, table source memo.cache) := by
    simp only [project, glue_self source lens before memo coupled]
  have simulated := map_run_simulateQ_eq_of_query_map_eq_inv'
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other')
    (flat (cachedImpl source) (handler source hmac other)) (Extends memo) (project source lens before memo)
    (fun query current prior result supported => extends_step hmac other' memo query current prior result supported)
    (fun query current prior => project_step source hmac lens other other' frame before memo query current prior)
    work (memo, enter lens before) ⟨[], rfl⟩
  rw [start] at simulated
  calc (simulateQ (cachedImpl source) ((simulateQ (handler source hmac other) work).run before)).run
        (table source memo.cache)
      = (fun result => ((result.1, result.2.1), result.2.2)) <$> ((fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ (cachedImpl source) ((simulateQ (handler source hmac other) work).run before)).run
            (table source memo.cache)) := by
        simp only [Functor.map_map, Prod.mk.eta, id_map']
    _ = _ := by
        rw [flattened, ← simulated, Functor.map_map]
        rfl


/-- Every supported actual memo driver result gives a well-formed glued entry state. The only extra premise is structural: the lens does not write the root-reference frontend. -/
theorem handler_wellFormed {α : Type} (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (lens : Lens n mlSource KemSK P S) (front : ∀ part value, (lens.put part value).front = part.front)
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P)
    (result : α × (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × S))
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other') work).run
        (memo, enter lens before))) :
    WellFormed source hmac result.2.1 (glue source lens before memo result.2) := by
  have kept := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program hmac other' work
    (memo, enter lens before) result prior.1 supported
  obtain ⟨fresh, grown⟩ := simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other') (Extends memo)
    (fun query current prior result supported => extends_step hmac other' memo query current prior result supported)
    work (memo, enter lens before) ⟨[], rfl⟩ result supported
  refine ⟨kept.1, fun _ => rfl, ?_, ?_⟩
  · intro ready live
    have same : (glue source lens before memo result.2).front = before.front := front (rest before) result.2.2
    rw [same] at live
    exact (kept.2 _ (prior.2.2.1 ready live)).1
  · intro active recorded
    change active ∈ newKeys memo.used result.2.1.used ++ before.inFlight at recorded
    rcases List.mem_append.mp recorded with recent | older
    · rw [grown, newKeys_append] at recent
      rw [grown]
      exact List.mem_append_left _ recent
    · exact (kept.2 active (prior.2.2.2 active older)).1

/-- Value requests of the entry driver run are bounded by the presence leaves reached, when the remaining interpreter issues none. -/
theorem handler_bound {α : Type} (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (quiet : ∀ query before, ((other query).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α) (count : ℕ)
    (bounded : work.IsQueryBoundP RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot count)
    (before : State n mlSource KemSK P) :
    ((simulateQ (handler source hmac other) work).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) count := by
  refine bounded.simulateQ_run_StateT_of_step (fun query current => ?_) before
  cases query with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot, ite_true]
    exact receive_bound source hmac selected current
  | inr old =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot, ite_false]
    exact quiet old current

/-- Every arbitrary-fuel reference driver issues at most one value request, by the one presence leaf it reaches. -/
theorem handler_drive_bound (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (quiet : ∀ query before, ((other query).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0)
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : State n mlSource KemSK P) :
    ((simulateQ (handler source hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 1 :=
  handler_bound source hmac other quiet _ 1
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots fuel frame) before

/-! #### Retention-store form -/

private theorem primitive_run {World α : Type} (hmac : HmacSha512)
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (value : S) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := World) other')) work).run
        (memo, (store, value)) =
      Prod.map id (fun after => (after.1, (store, after.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other') work).run
          (memo, value) := by
  refine (map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other')
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := World) other'))
    (fun after => (after.1, (store, after.2))) (fun query current => ?_) work (memo, value)).symm
  cases query with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run,
      Functor.map_map]
    rfl
  | inr old =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive, StateT.run, Functor.map_map]
    rfl

/-- The driver coupling against the memo driver of the retention stack, whose remaining interpreter keeps an arbitrary root-free token store unchanged. -/
theorem handler_real_retain {World α : Type} (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (lens : Lens n mlSource KemSK P S)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (frame : OtherFrame source lens other other')
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (count : ℕ)
    (coupled : Coupled source memo.cache before.entries) :
    Prod.map id Prod.fst <$> (simulateQ (realImpl source) ((simulateQ (handler source hmac other) work).run before)).run
        (table source memo.cache, count) =
      (fun result => ((result.1, glue source lens before memo (result.2.1, result.2.2.2)),
          table source result.2.1.cache)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := World) other')) work).run
          (memo, (store, enter lens before)) := by
  rw [primitive_run, Functor.map_map]
  exact handler_real source hmac lens other other' frame work memo before count coupled

/-- The invariant on every supported memo driver result of the retention stack. -/
theorem handler_wellFormed_retain {World α : Type} (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (lens : Lens n mlSource KemSK P S) (front : ∀ part value, (lens.put part value).front = part.front)
    (other' : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec α)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P)
    (result : α × (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State ×
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World × S)))
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := World) other')) work).run
        (memo, (store, enter lens before)))) :
    result.2.2.1 = store ∧ WellFormed source hmac result.2.1 (glue source lens before memo (result.2.1, result.2.2.2)) := by
  rw [primitive_run, support_map] at supported
  obtain ⟨plain, called, rfl⟩ := supported
  exact ⟨rfl, handler_wellFormed source hmac lens front other' work memo before plain prior called⟩


#guard_full_output_values receive excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source]
#guard_full_output_values receive includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember]
#guard_full_output_values handler excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source]
#guard_full_output_values handler includes [receive]
#guard_full_output_values receive_real includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_miss, RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.atom_hit,
  PqxdhRegistrationJointKemSecondEntry.indexed_miss]
#guard_full_output_values receive_wellFormed includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.remember_wellFormed]
#guard_full_output_values handler_real includes [receive_real, OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv']
#guard_full_output_values handler_wellFormed includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program]
#guard_full_output_values handler_drive_bound includes [receive_bound,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.table

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.settled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.real_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.real_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.table_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.table_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.coupled_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.coupled_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_miss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.remember_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.remember_alias

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.Rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.Rest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.rest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.assemble' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.assemble

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.Lens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.Lens

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.enter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.enter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.OtherFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.OtherFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.newKeys_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue_inFlight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue_inFlight

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue_rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue_rest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_drive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_drive_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_real_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_real_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_wellFormed_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler_wellFormed_retain

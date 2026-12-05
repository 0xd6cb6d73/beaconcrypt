-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog
/-! Per-callback trace facts for the uniform-root Word layer of the live indexed template. Each query of the root-valued source mode `ArchivalWordModeExpand.family` appends to the private pre-clear WordRead trace exactly the fixed-info WordRead of its own root request (`delta`, `query_trace`), so a whole adaptive program only extends the trace (`program_prefix`), and inside an observed low callback the fixed root replies returned to the template are exactly the replies of the WordReads appended by that callback (`observe_align`). Under the lazy uniform root oracle every recorded admitted opaque WordRead carries the cached uniform root of its own family coordinate (`Consistent`, `query_consistent`, `program_consistent`). Provenance is the position of an entry in the trace; no root bytes are compared. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead wordTrace)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (coordinate labels)
open PqxdhCorrelatedExpand (RootSpec)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

local notation "family" => RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed

/-- The WordReads that one source-mode query appends to the private trace: the fixed-info root request with its own reply, and nothing for every other query. -/
def delta (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query) :
    List (WordRead (Native (n := n) (source := source) (P := P)) KemSK) :=
  (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update query (before.1, (before.2.1, [])) reply (before.1, (before.2.1, []))).2.2

private theorem wordTrace_append {T : Type} (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordBase (T := T) (KemSK := KemSK))
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (reply : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query)
    (past : List (WordRead T KemSK)) :
    wordTrace before query reply past = past ++ wordTrace before query reply [] := by
  rcases query with query | selected
  · simp [wordTrace]
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed selected.1
    · simp [wordTrace, fixed]
    · simp [wordTrace, fixed]

/-- Every supported source-mode callback leaves the old trace in place and appends exactly its own `delta`. -/
theorem query_trace (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (z) (hz : z ∈ support ((family query).run before)) :
    z.2.2.2 = before.2.2 ++ delta query before z.1 := by
  rcases query with ambientQuery | ((primitive | rootQuery) | publicQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument, StateT.run] at hz
  all_goals simp only [support_map, Set.mem_image] at hz
  all_goals obtain ⟨r, hr, rfl⟩ := hz
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, PqxdhCorrelatedExpand.rootCoins,
      OracleComp.support_liftComp, RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, support_map, Set.mem_image] at hr
    obtain ⟨w, -, rfl⟩ := hr
    simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, PqxdhCorrelatedExpand.rootCoins,
      OracleComp.support_liftComp] at hr
    rcases primitive with other | (kem | publicKeyQuery)
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, support_map, Set.mem_image] at hr
      obtain ⟨w, -, rfl⟩ := hr
      simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run, support_map, Set.mem_image] at hr
      obtain ⟨w, -, rfl⟩ := hr
      simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
    · cases exposed
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary, Bool.false_eq_true, ite_false,
          StateT.run, StateT.lift, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
        obtain ⟨w, -, rfl⟩ := hr
        simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary, ite_true,
          RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run, support_map, Set.mem_image] at hr
        obtain ⟨w, -, rfl⟩ := hr
        simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, support_map,
      Set.mem_image] at hr
    obtain ⟨w, -, rfl⟩ := hr
    simp only [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
    exact wordTrace_append _ _ _ _
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation] at hr
    subst hr
    simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]


open PqxdhCorrelatedExpand (RootOracle)
open PqxdhCorrelatedExpandHybrid (uniformImpl)

/-- The lazy uniform root oracle only extends its cache along any root client. -/
theorem uniform_mono {α : Type} (oa : OracleComp RootSpec α) (cache : RootOracle.QueryCache)
    (y) (hy : y ∈ support ((simulateQ uniformImpl oa).run cache)) : cache ≤ y.2 := by
  induction oa using OracleComp.inductionOn generalizing cache y with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact le_rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    refine le_trans ?_ (ih x.1 x.2 y hy)
    rcases query with coin | label
    · simp [uniformImpl, QueryImpl.liftTarget] at hx
      obtain ⟨_, rfl⟩ := hx
      exact le_rfl
    · exact QueryImpl.withCaching_cache_le _ _ _ _ hx


/-- An admitted opaque root request under the uniform root oracle replies with the cached uniform root of its own family coordinate. -/
theorem root_cached (hmac : PqxdhSecretInputKdf.HmacSha512) (request : agreement.RootKdfRequest)
    (word : RegistrationNativeSecretWord.Word) (cache : RootOracle.QueryCache)
    (y) (hy : y ∈ support ((simulateQ uniformImpl (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word)).run cache)) :
    cache ≤ y.2 ∧ (word = .atom → RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request →
      ∃ r, y.2 (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request) = some r ∧
        y.1 = .Some (PqxdhRootTableInitialization.rootArray r)) := by
  refine ⟨uniform_mono _ cache y hy, fun atom admitted => ?_⟩
  subst atom
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_true, simulateQ_map,
    simulateQ_spec_query, StateT.run_map, support_map, Set.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x.1, QueryImpl.withCaching_run_caches _ _ _ _ hx, rfl⟩

/-- Every recorded admitted opaque WordRead carries the uniform-cache root of its own coordinate. -/
def Consistent {T : Type} (cache : RootOracle.QueryCache) (trace : List (WordRead T KemSK)) : Prop :=
  ∀ entry ∈ trace, ∀ m, coordinate entry = some m → ∃ r, cache m = some r ∧ entry.reply = .Some (PqxdhRootTableInitialization.rootArray r)

/-- Consistency survives cache growth. -/
theorem consistent_mono {T : Type} (cache later : RootOracle.QueryCache) (trace : List (WordRead T KemSK))
    (consistent : Consistent cache trace) (grows : cache ≤ later) : Consistent later trace := by
  intro entry recorded m coordinated
  obtain ⟨r, cached, reply⟩ := consistent entry recorded m coordinated
  exact ⟨r, QueryCache.le_def.mp grows cached, reply⟩


private theorem map_apply {S A B : Type} (change : A → B) (work : StateT S ProbComp A) (before : S) :
    (change <$> work) before = Prod.map change id <$> work before := StateT.run_map change work before

/-- Any output of a uniform-root run is a supported output of the root client itself. -/
theorem transfer {α : Type} (oa : OracleComp RootSpec α) (cache : RootOracle.QueryCache)
    (y) (hy : y ∈ support ((simulateQ uniformImpl oa).run cache)) : y.1 ∈ support oa := by
  apply OracleComp.support_simulateQ_run'_subset uniformImpl oa cache
  rw [StateT.run'_eq, support_map]
  exact ⟨y, hy, rfl⟩

private theorem delta_consistent (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache)
    (y) (hy : y ∈ support ((simulateQ uniformImpl ((family query).run before)).run cache)) :
    Consistent y.2 (delta query before y.1.1) := by
  intro entry recorded m coordinated
  rcases query with ambientQuery | ((primitive | ⟨request, word⟩) | publicQuery)
  · simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update] at recorded
  · simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update] at recorded
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, simulateQ_map] at hy
    rw [map_apply, map_apply, Functor.map_map, support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨-, fixed⟩ := root_cached setup.hmac request word cache x hx
    simp only [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, wordTrace] at recorded ⊢
    split_ifs at recorded
    · simp only [List.nil_append, List.mem_singleton] at recorded
      subst recorded
      cases word with
      | literal value => simp [coordinate] at coordinated
      | atom =>
        by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
        · simp only [coordinate, admitted, ite_true, Option.some.injEq] at coordinated
          subst coordinated
          exact fixed rfl admitted
        · simp [coordinate, admitted] at coordinated
    · simp at recorded
  · simp [delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update] at recorded

/-- One source-mode callback under the uniform root oracle preserves consistency of the whole trace. -/
theorem query_consistent (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache)
    (consistent : Consistent cache before.2.2)
    (y) (hy : y ∈ support ((simulateQ uniformImpl ((family query).run before)).run cache)) :
    Consistent y.2 y.1.2.2.2 := by
  have trace := query_trace setup ambient selected pairs publicKey challenge exposed query before y.1 (transfer _ cache y hy)
  have old := consistent_mono cache y.2 before.2.2 consistent (uniform_mono _ cache y hy)
  have new := delta_consistent setup ambient selected pairs publicKey challenge exposed query before cache y hy
  rw [trace]
  intro entry recorded
  rcases List.mem_append.mp recorded with recorded | recorded
  · exact old entry recorded
  · exact new entry recorded

/-- An entire adaptive source program under the uniform root oracle preserves consistency of the whole trace. -/
theorem program_consistent (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache)
    (consistent : Consistent cache before.2.2)
    (y) (hy : y ∈ support ((simulateQ uniformImpl ((simulateQ family work).run before)).run cache)) :
    Consistent y.2 y.1.2.2.2 := by
  induction work using OracleComp.inductionOn generalizing before cache y with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact consistent
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ih x.1.1 x.1.2 x.2
      (query_consistent setup ambient selected pairs publicKey challenge exposed query before cache consistent x hx) y hy

/-- An entire adaptive source program only appends to the private trace. -/
theorem program_prefix (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (z) (hz : z ∈ support ((simulateQ family work).run before)) :
    ∃ suffix, z.2.2.2 = before.2.2 ++ suffix := by
  induction work using OracleComp.inductionOn generalizing before z with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], by simp⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨suffix, later⟩ := ih x.1 x.2 z hz
    refine ⟨delta query before x.1 ++ suffix, ?_⟩
    rw [later, query_trace setup ambient selected pairs publicKey challenge exposed query before x hx, List.append_assoc]


open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs observeWord)

/-- The fixed root reply that the template observer records for one query. -/
def obsStep : (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) →
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query → Obs → Obs
  | .inr (.inl (.inr selected)), reply, past =>
      if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed selected.1 then past ++ ([reply] : Obs) else past
  | _, _, past => past

private theorem observe_run (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (past : Obs) :
    (observeWord query).run past =
      (do
        let reply ← (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query
        pure (reply, obsStep query reply past) : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) _) := by
  rcases query with ambientQuery | ((primitive | ⟨request, word⟩) | publicQuery)
  all_goals rfl

private theorem observe_step (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (past : Obs)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (z) (hz : z ∈ support ((simulateQ family ((observeWord query).run past)).run before)) :
    ∃ suffix, z.2.2.2 = before.2.2 ++ suffix ∧ z.1.2 = past ++ suffix.map (·.reply) := by
  rw [observe_run] at hz
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨delta query before x.1, query_trace setup ambient selected pairs publicKey challenge exposed query before x hx, ?_⟩
  rcases query with ambientQuery | ((primitive | ⟨request, word⟩) | publicQuery)
  · simp [obsStep, delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
  · simp [obsStep, delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
    · simp [obsStep, delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, wordTrace, fixed]
    · simp [obsStep, delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, wordTrace, fixed]
  · simp [obsStep, delta, RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]

/-- Inside an observed callback the recorded fixed root replies are exactly the replies of the WordReads appended by that callback, in order. -/
theorem observe_align (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (past : Obs)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (z) (hz : z ∈ support ((simulateQ family ((simulateQ observeWord work).run past)).run before)) :
    ∃ suffix, z.2.2.2 = before.2.2 ++ suffix ∧ z.1.2 = past ++ suffix.map (·.reply) := by
  induction work using OracleComp.inductionOn generalizing past before z with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨first, firstTrace, firstObs⟩ := observe_step setup ambient selected pairs publicKey challenge exposed query past before x hx
    obtain ⟨rest, restTrace, restObs⟩ := ih x.1.1 x.1.2 x.2 z hz
    exact ⟨first ++ rest, by rw [restTrace, firstTrace, List.append_assoc],
      by rw [restObs, firstObs, List.map_append, List.append_assoc]⟩

#guard_full_output_values query_consistent includes [query_trace, uniform_mono, consistent_mono]
#guard_full_output_values program_consistent includes [query_consistent]
#guard_full_output_values program_prefix includes [query_trace]
#guard_full_output_values observe_align includes [query_trace]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.delta

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.query_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.query_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.uniform_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.uniform_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.root_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.root_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.Consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.Consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.consistent_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.consistent_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.transfer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.query_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.query_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.program_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.program_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.obsStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.obsStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.observe_align' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.observe_align

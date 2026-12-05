-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordCore
/-! Tag-reporting wrapper over the uniform-root Word layer of the live indexed template (`LiveFsIndexedWord.expandService`). Each callback runs the original Word callback unchanged and additionally reports, in callback order, the reply bytes and the family coordinate (`WordOrdinal.coordinate`) of every fixed-info WordRead that this callback appended to the private trace; provenance is the trace position of the entry, never the reply bytes, so equal bytes at distinct coordinates are allowed. A ghost token-tag table records, at an Accept callback that returned a token handle, the coordinate of the last fixed WordRead of that same callback. The definitions, erasure (`erase`, `program_erase`) and provenance (`report_appended`) are in the imported module `RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordCore`; this module proves the remaining laws: every reported coordinate and every token tag is a coordinate of the new trace and hence of the private root-query log (`tag_logged`, `program_logged`, `query_log`, `program_log`); under the lazy uniform root oracle every reported coordinate `m` with bytes `b` has `b = rootArray r` for the cached root `r` at `m`, and token tags name such entries (`tag_sound`, `program_sound`, `token_sound`); in a low callback the observed fixed root replies are exactly the reported bytes (`aligned`). The laws are generic in the ambient service, the KEM-selected creation index and the selected Accept ordinal, so they apply to the live instantiation with `ArchivalRootKemSource.baseOther` and `selected := target.2.val`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord
open PqxdhKemIndCca
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec RootOracle)
open PqxdhCorrelatedExpandHybrid (uniformImpl)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec exposed liveWord)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (coordinate labels)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace (Consistent)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)

open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace (program_consistent transfer observe_align)

/-- Every token tag names a coordinate of the private WordRead trace. -/
def Logged (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) : Prop :=
  ∀ handle m, s.2 handle = some m → m ∈ labels s.1.2.2

private theorem reported_label {T : Type} (suffix : List (WordRead T KemSK)) (trace : List (WordRead T KemSK))
    (within : ∀ entry ∈ suffix, entry ∈ trace) (bytes : core.option.Option (Array Std.U8 32#usize)) (m : Message)
    (reported : (bytes, some m) ∈ suffix.map fun entry => (entry.reply, coordinate entry)) :
    ∃ entry ∈ trace, coordinate entry = some m ∧ entry.reply = bytes ∧ m ∈ labels trace := by
  obtain ⟨entry, recorded, same⟩ := List.mem_map.mp reported
  simp only [Prod.mk.injEq] at same
  exact ⟨entry, within entry recorded, same.2, same.1, List.mem_filterMap.mpr ⟨entry, within entry recorded, same.2⟩⟩

/-- Every reported coordinate and every token tag is a coordinate of the new trace, so it is in the root-query log. -/
theorem tag_logged (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (logged : Logged s)
    (z) (hz : z ∈ support ((wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s)) :
    (∀ bytes m, (bytes, some m) ∈ z.1.2 → m ∈ labels z.2.1.2.2) ∧ Logged z.2 := by
  obtain ⟨suffix, appended, reportEq⟩ := report_appended setup checks ambient selected pairs publicKey challenge selectedAccept query s z hz
  have within : ∀ entry ∈ suffix, entry ∈ z.2.1.2.2 := fun entry recorded => by
    rw [appended]
    exact List.mem_append_right _ recorded
  have reportedLabel : ∀ bytes m, (bytes, some m) ∈ z.1.2 → m ∈ labels z.2.1.2.2 := fun bytes m reported => by
    rw [reportEq] at reported
    obtain ⟨_, _, _, _, labelled⟩ := reported_label suffix z.2.1.2.2 within bytes m reported
    exact labelled
  refine ⟨reportedLabel, ?_⟩
  intro handle m tagged
  rw [tag_step setup checks ambient selected pairs publicKey challenge selectedAccept query s z hz] at tagged
  rcases tokenUpdate_cases query z.1.1 z.1.2 s.2 handle with old | new
  · have earlier := logged handle m (old ▸ tagged)
    rw [appended, labels, List.filterMap_append]
    exact List.mem_append_left _ earlier
  · rw [new] at tagged
    obtain ⟨last, isLast, tagEq⟩ := Option.bind_eq_some_iff.mp tagged
    exact reportedLabel last.1 m (by
      rw [← tagEq]
      exact List.mem_of_getLast? isLast)


/-- Token tags stay trace coordinates along an entire adaptive program over the tag-reporting interface. -/
theorem program_logged (work : OracleComp (TagSpec (n := n) (source := source) (KemSK := KemSK)) Value)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (logged : Logged s)
    (z) (hz : z ∈ support ((simulateQ (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept) work).run s)) :
    Logged z.2 := by
  induction work using OracleComp.inductionOn generalizing s z with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact logged
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    exact ih x.1 x.2 (tag_logged setup checks ambient selected pairs publicKey challenge selectedAccept query s logged x hx).2 z hz

open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)

/-- The private root-query log of one wrapper callback ends with exactly the coordinates of the new trace. -/
theorem query_log (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s)).run (labels s.1.2.2) =
      (fun result => (result, labels result.2.1.2.2)) <$>
        (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s := by
  rw [wrapper_run, simulateQ_map, StateT.run_map,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.query_log setup checks ambient selected pairs publicKey challenge selectedAccept query s.1,
    Functor.map_map, Functor.map_map]

/-- The whole adaptive wrapper program keeps the root-query log equal to the coordinates of the private trace. -/
theorem program_log (work : OracleComp (TagSpec (n := n) (source := source) (KemSK := KemSK)) Value)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((simulateQ (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept) work).run s)).run (labels s.1.2.2) =
      (fun result => (result, labels result.2.1.2.2)) <$>
        (simulateQ (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept) work).run s := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value => simp [StateT.run_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
    rw [query_log setup checks ambient selected pairs publicKey challenge selectedAccept query s, bind_map_left, map_bind]
    exact bind_congr fun result => ih result.1 result.2

/-- Uniform-cache soundness of a tagged Word state: its trace is consistent with the cache and its token tags are trace coordinates. -/
def Sound (cache : RootOracle.QueryCache) (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) : Prop :=
  Consistent cache s.1.2.2 ∧ Logged s

/-- A fresh tagged Word state with an empty trace and no token tags is sound for every cache. -/
theorem sound_start (cache : RootOracle.QueryCache) (word : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (empty : word.2.2 = []) : Sound cache (word, fun _ => none) := by
  refine ⟨?_, ?_⟩
  · intro entry recorded
    rw [empty] at recorded
    cases recorded
  · intro handle m tagged
    cases tagged

/-- Under the uniform root oracle, every reported coordinate `m` with reply bytes `b` has `b = rootArray r` for the cached uniform root `r` at `m`, and soundness is preserved. -/
theorem tag_sound (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache)
    (sound : Sound cache s)
    (y) (hy : y ∈ support ((simulateQ uniformImpl ((wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s)).run cache)) :
    Sound y.2 y.1.2 ∧ ∀ bytes m, (bytes, some m) ∈ y.1.1.2 →
      ∃ r, y.2 m = some r ∧ bytes = .Some (PqxdhRootTableInitialization.rootArray r) := by
  have reached := transfer _ cache y hy
  obtain ⟨suffix, appended, reportEq⟩ := report_appended setup checks ambient selected pairs publicKey challenge selectedAccept query s y.1 reached
  have logged := (tag_logged setup checks ambient selected pairs publicKey challenge selectedAccept query s sound.2 y.1 reached).2
  rw [wrapper_run, simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have consistent := program_consistent setup ambient selected pairs publicKey challenge (exposed selectedAccept query)
    (liveWord setup checks query) s.1 cache sound.1 x hx
  refine ⟨⟨consistent, logged⟩, fun bytes m reported => ?_⟩
  have within : ∀ entry ∈ suffix, entry ∈ x.1.2.2.2 := fun entry recorded => by
    rw [appended]
    exact List.mem_append_right _ recorded
  rw [reportEq] at reported
  obtain ⟨entry, recorded, coordinated, replied, -⟩ := reported_label suffix x.1.2.2.2 within bytes m reported
  obtain ⟨r, cached, rooted⟩ := consistent entry recorded m coordinated
  exact ⟨r, cached, replied ▸ rooted⟩

/-- Soundness is preserved along an entire adaptive program over the tag-reporting interface under the uniform root oracle. -/
theorem program_sound (work : OracleComp (TagSpec (n := n) (source := source) (KemSK := KemSK)) Value)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache)
    (sound : Sound cache s)
    (y) (hy : y ∈ support ((simulateQ uniformImpl ((simulateQ (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept) work).run s)).run cache)) :
    Sound y.2 y.1.2 := by
  induction work using OracleComp.inductionOn generalizing s cache y with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact sound
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ih x.1.1 x.1.2 x.2
      (tag_sound setup checks ambient selected pairs publicKey challenge selectedAccept query s cache sound x hx).1 y hy

/-- A token tag of a sound state names a trace WordRead whose reply is the cached uniform root of that coordinate. -/
theorem token_sound (cache : RootOracle.QueryCache) (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (sound : Sound cache s) (handle : Nat) (m : Message) (tagged : s.2 handle = some m) :
    ∃ r, cache m = some r ∧ ∃ entry ∈ s.1.2.2, coordinate entry = some m ∧
      entry.reply = .Some (PqxdhRootTableInitialization.rootArray r) := by
  obtain ⟨entry, recorded, coordinated⟩ := List.mem_filterMap.mp (sound.2 handle m tagged)
  obtain ⟨r, cached, rooted⟩ := sound.1 entry recorded m coordinated
  exact ⟨r, cached, entry, recorded, coordinated, rooted⟩

/-- In a low callback the template's observed fixed root replies are exactly the reply bytes of the report. -/
theorem aligned (ordinal : Nat) (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (z) (hz : z ∈ support ((wrapper setup checks ambient selected pairs publicKey challenge selectedAccept (.inl (.inl (ordinal, low)))).run s)) :
    z.1.1.2 = z.1.2.map Prod.fst := by
  rw [wrapper_run, support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨suffix, appended, observed⟩ := observe_align setup ambient selected pairs publicKey challenge
    (exposed selectedAccept (.inl (.inl (ordinal, low))))
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low) [] s.1 x hx
  show x.1.2 = (report s.1.2.2 x.2.2.2).map Prod.fst
  rw [observed, report, appended, List.drop_left, List.map_map, List.nil_append]
  rfl

#guard_full_output_values query_log includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.query_log]
#guard_full_output_values tag_logged includes [report_appended, tokenUpdate_cases, tag_step]
#guard_full_output_values tag_sound includes [report_appended, tag_logged,
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.program_consistent]
#guard_full_output_values aligned includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.observe_align]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.Logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.Logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.query_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.query_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.Sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.Sound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.sound_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.sound_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_sound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_sound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.token_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.token_sound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.aligned

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCapture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
/-! Relating fixed-root observations to the private source collector. Indexed Accept ordinals and source callback clocks are distinct. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
variable {n : Nat} {KemSK E S : Type} {source : RegistrationNativeMldsa.Source}

def fixedReplies (roots : List (Root S)) : Obs :=
  (roots.filter (fun root => decide (RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed root.request))).map (·.reply)

/-- Entering a callback changes source clock and opening metadata, but not collected roots. -/
theorem enter_replies (query : Low.Domain) (native : S) (before : Trace S) :
    fixedReplies (enter query native before).roots = fixedReplies before.roots := rfl

/-- A collector root record appends its actual optional reply exactly when the request uses the fixed root label. -/
theorem root_record_replies (request : agreement.RootKdfRequest)
    (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (native : S) (before : Trace S) :
    fixedReplies (record (n := n) (source := source) (E := E) (KemSK := KemSK)
      (.inr (.inl request)) reply native before).roots =
      fixedReplies before.roots ++ (if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then [reply] else []) := by
  simp only [record, fixedReplies, List.filter_append, List.map_append]
  split <;> simp_all

/-- One forwarded observed query and the collector execute the same native state transition and record the same fixed replies. -/
theorem query_coupled
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S × Trace S) :
    (fun result => (result.1.1, (result.2, result.1.2))) <$>
      (simulateQ implementation ((observeRoot query).run (fixedReplies before.2.roots))).run before.1 =
    (fun result => (result.1, (result.2.1, fixedReplies result.2.2.roots))) <$>
      ((handler implementation query).run before) := by
  cases query with
  | inl query =>
    simp [observeRoot, handler, record, StateT.run]
    change _ <$> (do let (a, s) ← (implementation (.inl query)).run before.1
                     pure ((a, fixedReplies before.2.roots), s)) = _
    simp only [bind_pure_comp, Functor.map_map]
    rfl
  | inr query =>
    cases query with
    | inl request =>
      let rootRun : ProbComp (core.option.Option (Array Std.U8 32#usize) × S) :=
        (implementation (.inr (.inl request))).run before.1
      by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
      · simp [observeRoot, rootQuery, handler, record, fixedReplies, StateT.run, List.filter_append, fixed]
        change _ <$> (do let (a, s) ← rootRun
                         pure ((a, fixedReplies before.2.roots ++ [a]), s)) = _
        simp only [bind_pure_comp, Functor.map_map]
        rfl
      · simp [observeRoot, rootQuery, handler, record, fixedReplies, StateT.run, List.filter_append, fixed]
        change _ <$> (do let (a, s) ← rootRun
                         pure ((a, fixedReplies before.2.roots), s)) = _
        simp only [bind_pure_comp, Functor.map_map]
        rfl
    | inr query =>
      simp [observeRoot, handler, record, StateT.run]
      change _ <$> (do let (a, s) ← (implementation (.inr (.inr query))).run before.1
                       pure ((a, fixedReplies before.2.roots), s)) = _
      simp only [bind_pure_comp, Functor.map_map]
      rfl


/-- Run the observed root callback against the actual backend, keeping observations private. -/
noncomputable def observedHandler
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × Obs) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.2, result.1.2))) <$>
    (simulateQ implementation ((observeRoot query).run before.2)).run before.1

def projectTrace (before : S × Trace S) : S × Obs := (before.1, fixedReplies before.2.roots)

/-- Arbitrary adaptive source callback programs retain exact replies, backend and fixed-root observations under collector projection. -/
theorem program_coupled {Value : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × Trace S) :
    Prod.map id projectTrace <$> (simulateQ (handler implementation) work).run before =
      (simulateQ (observedHandler implementation) work).run (projectTrace before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ projectTrace _ work before
  intro query current
  exact (query_coupled implementation query current).symm

/-- The same actual observer with observation state before backend state. -/
noncomputable def observedSwapped
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (Obs × S) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ implementation ((observeRoot query).run before.1)).run before.2

def projectSwapped (before : S × Trace S) : Obs × S := (fixedReplies before.2.roots, before.1)

/-- The nested observer and backend simulation compose into one stateful interpreter. -/
theorem observed_program {Value : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (past : Obs) (before : S) :
    (simulateQ implementation ((simulateQ observeRoot work).run past)).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$> (simulateQ (observedSwapped implementation) work).run (past, before) := by
  apply simulateQ_StateT_StateT_compose observeRoot implementation (observedSwapped implementation)
  intro query observation native
  simp only [observedSwapped, StateT.run, Functor.map_map]
  change _ = id <$> _
  rw [id_map]

/-- Collector execution and the actual nested observer retain the same replies, backend and filtered trace. -/
theorem collector_program {Value : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × Trace S) :
    Prod.map id projectSwapped <$> (simulateQ (handler implementation) work).run before =
      (simulateQ (observedSwapped implementation) work).run (projectSwapped before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ projectSwapped _ work before
  intro query current
  change (fun result => (result.1, (fixedReplies result.2.2.roots, result.2.1))) <$>
    ((handler implementation query).run current) = _
  have same := (query_coupled implementation query current).symm
  have mapped := congrArg (fun result => (fun r => (r.1, (r.2.2, r.2.1))) <$> result) same
  simpa only [Functor.map_map, Function.comp_def, projectSwapped, observedSwapped, StateT.run] using mapped

/-- The full nested observer and collector have identical reply, backend and fixed-reply list. -/
theorem collector_observer {Value : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × Trace S) :
    (simulateQ implementation ((simulateQ observeRoot work).run (fixedReplies before.2.roots))).run before.1 =
      (fun result => ((result.1, fixedReplies result.2.2.roots), result.2.1)) <$>
        (simulateQ (handler implementation) work).run before := by
  rw [observed_program]
  change (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (simulateQ (observedSwapped implementation) work).run (projectSwapped before) = _
  rw [← collector_program implementation work before]
  simp only [Functor.map_map]
  rfl

/-- Adding a private observation earlier does not alter any forwarded query or reply. -/
theorem query_prefix (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (earlier past : Obs) :
    Prod.map id (fun obs => earlier ++ obs) <$> (observeRoot query).run past =
      (observeRoot query).run (earlier ++ past) := by
  cases query with
  | inl query => simp [observeRoot, StateT.run, Functor.map_map]
  | inr query =>
    cases query with
    | inl request =>
      by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request <;>
        simp [observeRoot, rootQuery, StateT.run, Functor.map_map, fixed, List.append_assoc]
    | inr query => simp [observeRoot, StateT.run, Functor.map_map]

/-- The same earlier law holds for every adaptive root-aware callback program. -/
theorem program_prefix {Value : Type}
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (earlier past : Obs) :
    Prod.map id (fun obs => earlier ++ obs) <$> (simulateQ observeRoot work).run past =
      (simulateQ observeRoot work).run (earlier ++ past) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq observeRoot observeRoot (fun obs => earlier ++ obs)
    (fun query state => query_prefix query earlier state) work past

/-- Empty-start observation equals the newly appended fixed-reply suffix and preserves the actual backend. -/
theorem collector_new_replies {Value : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × Trace S) :
    (simulateQ implementation ((simulateQ observeRoot work).run [])).run before.1 =
      (fun result => ((result.1, (fixedReplies result.2.2.roots).drop (fixedReplies before.2.roots).length), result.2.1)) <$>
        (simulateQ (handler implementation) work).run before := by
  have prefixed := program_prefix work (fixedReplies before.2.roots) []
  simp only [List.append_nil] at prefixed
  have executed := congrArg (fun program => (simulateQ implementation program).run before.1) prefixed
  simp only [simulateQ_map, StateT.run_map] at executed
  rw [collector_observer] at executed
  have stripped := congrArg (fun program => (fun result => ((result.1.1, result.1.2.drop (fixedReplies before.2.roots).length), result.2)) <$> program) executed
  simp only [Functor.map_map, Prod.map, id_eq, List.drop_append_length, Prod.eta] at stripped
  change id <$> _ = _ at stripped
  rw [id_map] at stripped
  exact stripped

private theorem record_extends
    (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (native : S) (before : Trace S) :
    ∃ later, (record query reply native before).roots = before.roots ++ later := by
  cases query with
  | inl query => exact ⟨[], by simp [record]⟩
  | inr query =>
    cases query with
    | inl request => exact ⟨[_], rfl⟩
    | inr query => exact ⟨[], by simp [record]⟩

/-- Collector execution appends roots without deleting or changing earlier records. -/
theorem program_extends {Value : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S × Trace S) (result : Value × (S × Trace S))
    (supported : result ∈ support ((simulateQ (handler implementation) work).run before)) :
    ∃ later, result.2.2.roots = before.2.roots ++ later := by
  apply PqxdhRecordLiftFlat.support_keep_oracle (handler implementation)
    (fun current => ∃ later, current.2.roots = before.2.roots ++ later) _ work before ⟨[], by simp⟩ result supported
  intro query current prior actual called
  simp only [handler, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actualRun, _, same⟩ := called
  cases same
  obtain ⟨earlier, earlierEq⟩ := prior
  obtain ⟨later, laterEq⟩ := record_extends query actualRun.1 current.1 current.2
  exact ⟨earlier ++ later, by rw [laterEq, earlierEq, List.append_assoc]⟩

/-- Filtering the newly appended roots is the new fixed-reply suffix. -/
theorem fixed_suffix (earlier later : List (Root S)) :
    (fixedReplies (earlier ++ later)).drop (fixedReplies earlier).length =
      fixedReplies ((earlier ++ later).drop earlier.length) := by
  simp [fixedReplies, List.filter_append, List.map_append]

/-- Empty-start observation is the fixed-filtered suffix of newly collected roots, with the complete backend retained. -/
theorem collector_suffix {Value : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × Trace S) :
    (simulateQ implementation ((simulateQ observeRoot work).run [])).run before.1 =
      (fun result => ((result.1, fixedReplies (result.2.2.roots.drop before.2.roots.length)), result.2.1)) <$>
        (simulateQ (handler implementation) work).run before := by
  rw [collector_new_replies]
  simp only [map_eq_bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro result supported
  obtain ⟨later, roots⟩ := program_extends implementation work before result supported
  simp only [Function.comp_def]
  rw [roots, fixed_suffix]

/-- An actual indexed low callback records exactly the fixed-root replies newly appended by its source collector. -/
theorem low_coupled {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : Nat × Low.Domain) (before : S × Trace S) :
    (simulateQ implementation (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot setup checks (.inl (.inl query)))).run before.1 =
      (fun result => ((result.1, fixedReplies (result.2.2.roots.drop before.2.roots.length)), result.2.1)) <$>
        ((low setup checks implementation query.2).run before) := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot, low, StateT.run, enter, begin] using
    collector_suffix implementation (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query.2)
      (before.1, enter query.2 before.1 before.2)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.fixedReplies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.fixedReplies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.enter_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.enter_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.root_record_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.root_record_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.query_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.query_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.observedHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.observedHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.projectTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.projectTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.program_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.program_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.observedSwapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.observedSwapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.projectSwapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.projectSwapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.observed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.observed_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_observer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_new_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_new_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.program_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.program_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.fixed_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.fixed_suffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.collector_suffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.low_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector.low_coupled

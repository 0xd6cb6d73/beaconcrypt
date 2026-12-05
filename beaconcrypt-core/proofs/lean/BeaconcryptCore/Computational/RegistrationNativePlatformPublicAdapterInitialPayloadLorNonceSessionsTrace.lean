-- SPDX-License-Identifier: 0BSD
import VCVio.OracleComp.SimSemantics.StateT.Basic
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
/-! Generic event traces of oracle programs, used by the nonce-reuse session argument of the initial-payload bound.

A classifier assigns an optional event to every query and answer. The trace semantics forwards each query unchanged and appends the event of the answered query. Because an oracle program's support lets every query return any answer, the traces of a program describe every event sequence that any actual interpreter can produce: a stateful logger that runs an arbitrary interpreter and appends the same events always ends with a trace of the program (`logged_trace`), and erasing the log gives back the original interpreter run (`logged_erases`). The remaining lemmas compute traces through `pure`, `bind`, a single query, an output map and an embedding of one specification into another, and bound how many events of a given kind a query-bounded program can emit. Nothing here is specific to the protocol. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace

section Trace
variable {ι ι' σ α β Ev : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- Forward a query and append the event its answer is classified as. -/
def traceImpl (cls : (q : spec.Domain) → spec.Range q → Option Ev) :
    QueryImpl spec (StateT (List Ev) (OracleComp spec)) := fun q log => do
  let answer ← (spec.query q : OracleComp spec (spec.Range q))
  pure (answer, log ++ (cls q answer).toList)

/-- Every result paired with the event sequence of one supported path of the program. -/
def Traces (cls : (q : spec.Domain) → spec.Range q → Option Ev) (oa : OracleComp spec α) : Set (α × List Ev) :=
  support ((simulateQ (traceImpl cls) oa).run [])

variable (cls : (q : spec.Domain) → spec.Range q → Option Ev)

private theorem step_shift (log : List Ev) (q : spec.Domain) (state : List Ev) :
    Prod.map id (fun rest => log ++ rest) <$> (traceImpl cls q).run state = (traceImpl cls q).run (log ++ state) := by
  simp only [traceImpl, StateT.run, map_bind, map_pure, Prod.map_apply, id_eq, List.append_assoc]

private theorem run_shift (oa : OracleComp spec α) (log : List Ev) :
    (simulateQ (traceImpl cls) oa).run log =
      (fun z => (z.1, log ++ z.2)) <$> (simulateQ (traceImpl cls) oa).run [] := by
  have shifted := map_run_simulateQ_eq_of_query_map_eq (traceImpl cls) (traceImpl cls) (fun rest => log ++ rest)
    (step_shift cls log) oa []
  rw [List.append_nil] at shifted
  rw [← shifted]
  rfl

/-- Running the trace semantics from a nonempty log only prefixes that log. -/
theorem mem_run_iff (oa : OracleComp spec α) (log : List Ev) (z : α × List Ev) :
    z ∈ support ((simulateQ (traceImpl cls) oa).run log) ↔ ∃ w ∈ Traces cls oa, z = (w.1, log ++ w.2) := by
  rw [run_shift, support_map]
  constructor
  · rintro ⟨w, member, rfl⟩
    exact ⟨w, member, rfl⟩
  · rintro ⟨w, member, rfl⟩
    exact ⟨w, member, rfl⟩

theorem traces_pure (value : α) (z : α × List Ev) : z ∈ Traces cls (pure value : OracleComp spec α) ↔ z = (value, []) := by
  simp only [Traces, simulateQ_pure, StateT.run_pure, mem_support_pure_iff]

theorem traces_bind (oa : OracleComp spec α) (next : α → OracleComp spec β) (z : β × List Ev) :
    z ∈ Traces cls (oa >>= next) ↔
      ∃ y ∈ Traces cls oa, ∃ w ∈ Traces cls (next y.1), z = (w.1, y.2 ++ w.2) := by
  simp only [Traces, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
  constructor
  · rintro ⟨y, first, later⟩
    obtain ⟨w, member, rfl⟩ := (mem_run_iff cls _ y.2 z).mp later
    exact ⟨y, first, w, member, rfl⟩
  · rintro ⟨y, first, w, member, rfl⟩
    exact ⟨y, first, (mem_run_iff cls _ y.2 _).mpr ⟨w, member, rfl⟩⟩

theorem traces_query (q : spec.Domain) (z : spec.Range q × List Ev) :
    z ∈ Traces cls (spec.query q : OracleComp spec (spec.Range q)) ↔ z = (z.1, (cls q z.1).toList) := by
  simp only [Traces, simulateQ_spec_query, traceImpl, StateT.run, List.nil_append, bind_pure_comp, support_map,
    support_query, Set.image_univ, Set.mem_range]
  constructor
  · rintro ⟨answer, rfl⟩
    rfl
  · intro same
    exact ⟨z.1, same.symm⟩

theorem traces_query_bind (q : spec.Domain) (next : spec.Range q → OracleComp spec β) (z : β × List Ev) :
    z ∈ Traces cls ((spec.query q : OracleComp spec (spec.Range q)) >>= next) ↔
      ∃ answer, ∃ w ∈ Traces cls (next answer), z = (w.1, (cls q answer).toList ++ w.2) := by
  rw [traces_bind]
  constructor
  · rintro ⟨y, first, w, member, rfl⟩
    rw [traces_query] at first
    rw [first]
    exact ⟨y.1, w, member, rfl⟩
  · rintro ⟨answer, w, member, rfl⟩
    exact ⟨(answer, (cls q answer).toList), (traces_query cls q _).mpr rfl, w, member, rfl⟩

theorem traces_map (oa : OracleComp spec α) (f : α → β) (z : β × List Ev) :
    z ∈ Traces cls (f <$> oa) ↔ ∃ y ∈ Traces cls oa, z = (f y.1, y.2) := by
  simp only [Traces, simulateQ_map, StateT.run_map, support_map, Set.mem_image]
  constructor
  · rintro ⟨y, member, rfl⟩
    exact ⟨y, member, rfl⟩
  · rintro ⟨y, member, rfl⟩
    exact ⟨y, member, rfl⟩

/-- A program with at most `k` queries of class `p` emits at most `k` events whose kind is only produced by such queries. -/
theorem count_le (p : ι → Prop) [DecidablePred p] (kind : Ev → Bool)
    (classified : ∀ q answer event, cls q answer = some event → kind event = true → p q) :
    ∀ (k : Nat) (oa : OracleComp spec α), oa.IsQueryBoundP p k → ∀ z ∈ Traces cls oa, z.2.countP kind ≤ k := by
  intro k oa
  induction oa using OracleComp.inductionOn generalizing k with
  | pure value =>
    intro _ z member
    rw [traces_pure] at member
    rw [member]
    exact Nat.zero_le _
  | query_bind query next ih =>
    intro bounded z member
    rw [isQueryBoundP_query_bind_iff] at bounded
    rw [traces_query_bind] at member
    obtain ⟨answer, w, later, rfl⟩ := member
    have rest := ih answer _ (bounded.2 answer) w later
    rw [List.countP_append]
    by_cases hit : p query
    · have positive : 0 < k := bounded.1.resolve_left (not_not.mpr hit)
      have single : ((cls query answer).toList).countP kind ≤ 1 := by
        cases cls query answer with
        | none => simp only [Option.toList_none, List.countP_nil, Nat.zero_le]
        | some event =>
          simp only [Option.toList_some, List.countP_cons, List.countP_nil, Nat.zero_add]
          split <;> omega
      simp only [hit, ite_true] at rest
      omega
    · have none : ((cls query answer).toList).countP kind = 0 := by
        cases emitted : cls query answer with
        | none => simp only [Option.toList_none, List.countP_nil]
        | some event =>
          simp only [Option.toList_some, List.countP_cons, List.countP_nil, Nat.zero_add]
          split
          · next same => exact (hit (classified query answer event emitted same)).elim
          · rfl
      simp only [hit, ite_false] at rest
      omega

/-- Interpreting each query by a subprogram whose traces are exactly the classified event of that query preserves traces. -/
theorem simulate_subset (cls' : (q : spec'.Domain) → spec'.Range q → Option Ev)
    (embed : QueryImpl spec (OracleComp spec'))
    (step : ∀ q, ∀ y ∈ Traces cls' (embed q), y.2 = (cls q y.1).toList) :
    ∀ (oa : OracleComp spec α), ∀ z ∈ Traces cls' (simulateQ embed oa), z ∈ Traces cls oa := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro z member
    rw [simulateQ_pure, traces_pure] at member
    rw [traces_pure]
    exact member
  | query_bind query next ih =>
    intro z member
    rw [simulateQ_bind, simulateQ_spec_query, traces_bind] at member
    obtain ⟨y, first, w, later, rfl⟩ := member
    rw [traces_query_bind]
    exact ⟨y.1, w, ih y.1 w later, by rw [step query y first]⟩

/-- A program whose queries are all unclassified has only empty traces. -/
theorem traces_silent (silent : ∀ q answer, cls q answer = none) (oa : OracleComp spec α) :
    ∀ z ∈ Traces cls oa, z.2 = [] := by
  intro z member
  have counted := count_le cls (fun _ => False) (fun _ => true)
    (fun q answer event emitted _ => by rw [silent q answer] at emitted; cases emitted) 0 oa (isQueryBoundP_false oa 0) z member
  rw [List.countP_true] at counted
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp counted)

/-- A property of event lists that holds for the empty list and is closed under concatenation holds for every trace of a stateful simulation whose single query steps satisfy it. -/
theorem closed_run {ι₀ : Type} {spec₀ : OracleSpec ι₀} (closed : List Ev → Prop) (nil : closed [])
    (append : ∀ first second, closed first → closed second → closed (first ++ second))
    (impl : QueryImpl spec₀ (StateT σ (OracleComp spec)))
    (step : ∀ q state, ∀ y ∈ Traces cls ((impl q).run state), closed y.2) :
    ∀ (oa : OracleComp spec₀ α) (state : σ), ∀ z ∈ Traces cls ((simulateQ impl oa).run state), closed z.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro state z member
    rw [simulateQ_pure, StateT.run_pure, traces_pure] at member
    rw [member]
    exact nil
  | query_bind query next ih =>
    intro state z member
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, traces_bind] at member
    obtain ⟨y, first, w, later, rfl⟩ := member
    exact append _ _ (step query state y first) (ih y.1.1 y.1.2 w later)

/-- A stateful interpreter that also appends the classified event of every answered query. -/
def logged (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    QueryImpl spec (StateT (σ × List Ev) (OracleComp spec')) := fun q before =>
  (fun result => (result.1, (result.2, before.2 ++ (cls q result.1).toList))) <$> (impl q).run before.1

/-- The appended log of every supported logged run is the starting log followed by a trace of the program. -/
theorem logged_trace (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    ∀ (oa : OracleComp spec α) (state : σ) (log : List Ev),
      ∀ z ∈ support ((simulateQ (logged cls impl) oa).run (state, log)),
        ∃ w ∈ Traces cls oa, z.1 = w.1 ∧ z.2.2 = log ++ w.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro state log z member
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact ⟨(value, []), (traces_pure cls value _).mpr rfl, rfl, (List.append_nil log).symm⟩
  | query_bind query next ih =>
    intro state log z member
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at member
    obtain ⟨middle, first, later⟩ := member
    simp only [logged, StateT.run, support_map, Set.mem_image] at first
    obtain ⟨result, _called, rfl⟩ := first
    obtain ⟨w, member, same, appended⟩ := ih result.1 result.2 _ z later
    refine ⟨(w.1, (cls query result.1).toList ++ w.2), (traces_query_bind cls query next _).mpr ⟨result.1, w, member, rfl⟩,
      same, ?_⟩
    rw [appended, List.append_assoc]

/-- Any stateful interpreter whose state carries a log that grows exactly by the classified event of each answered query ends every supported run with the starting log followed by a trace of the program. -/
theorem log_trace (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (logOf : σ → List Ev)
    (grows : ∀ q state, ∀ r ∈ support ((impl q).run state), logOf r.2 = logOf state ++ (cls q r.1).toList) :
    ∀ (oa : OracleComp spec α) (state : σ),
      ∀ z ∈ support ((simulateQ impl oa).run state), ∃ w ∈ Traces cls oa, z.1 = w.1 ∧ logOf z.2 = logOf state ++ w.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro state z member
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact ⟨(value, []), (traces_pure cls value _).mpr rfl, rfl, (List.append_nil _).symm⟩
  | query_bind query next ih =>
    intro state z member
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at member
    obtain ⟨middle, first, later⟩ := member
    obtain ⟨w, traced, same, appended⟩ := ih middle.1 middle.2 z later
    refine ⟨(w.1, (cls query middle.1).toList ++ w.2), (traces_query_bind cls query next _).mpr ⟨middle.1, w, traced, rfl⟩,
      same, ?_⟩
    rw [appended, grows query state middle first, List.append_assoc]

/-- Erasing the private log recovers the original interpreter run, including its complete state. -/
theorem logged_erases (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (oa : OracleComp spec α)
    (state : σ) (log : List Ev) :
    Prod.map id Prod.fst <$> (simulateQ (logged cls impl) oa).run (state, log) = (simulateQ impl oa).run state :=
  map_run_simulateQ_eq_of_query_map_eq (logged cls impl) impl Prod.fst
    (fun q before => by
      simp only [logged, StateT.run, Functor.map_map, Prod.map_def, id_eq]
      exact id_map _) oa (state, log)

end Trace

section Invariant
variable {ι ι' σ α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- A state invariant preserved by every supported query step holds after every supported complete run. -/
theorem invariant (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (inv : σ → Prop)
    (step : ∀ q state, inv state → ∀ z ∈ support ((impl q).run state), inv z.2) :
    ∀ (oa : OracleComp spec α) (state : σ), inv state → ∀ z ∈ support ((simulateQ impl oa).run state), inv z.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro state holds z member
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact holds
  | query_bind query next ih =>
    intro state holds z member
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at member
    obtain ⟨middle, first, later⟩ := member
    exact ih middle.1 middle.2 (step query state holds middle first) z later

/-- A stateless interpreter can only shrink the support of a program. -/
theorem support_simulate_subset (embed : QueryImpl spec (OracleComp spec')) :
    ∀ (oa : OracleComp spec α), support (simulateQ embed oa) ⊆ support oa := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro x member
    simp only [simulateQ_pure, mem_support_pure_iff] at member ⊢
    exact member
  | query_bind query next ih =>
    intro x member
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at member ⊢
    obtain ⟨answer, _, later⟩ := member
    exact ⟨answer, mem_support_query query answer, ih answer later⟩

/-- A joint invariant of an inner stateful interpreter and an outer stateful interpreter of its base oracle, preserved by every single fused query step, holds after every supported fused run. -/
theorem fused_invariant {ι'' σ' : Type} {spec'' : OracleSpec ι''}
    (inner : QueryImpl spec (StateT σ (OracleComp spec'))) (outer : QueryImpl spec' (StateT σ' (OracleComp spec'')))
    (inv : σ → σ' → Prop)
    (step : ∀ q state state', inv state state' →
      ∀ x ∈ support ((simulateQ outer ((inner q).run state)).run state'), inv x.1.2 x.2) :
    ∀ (oa : OracleComp spec α) (state : σ) (state' : σ'), inv state state' →
      ∀ x ∈ support ((simulateQ outer ((simulateQ inner oa).run state)).run state'), inv x.1.2 x.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure value =>
    intro state state' holds x member
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact holds
  | query_bind query next ih =>
    intro state state' holds x member
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at member
    obtain ⟨middle, first, later⟩ := member
    exact ih middle.1.1 middle.1.2 middle.2 (step query state state' holds middle first) x later

end Invariant

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traceImpl' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traceImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.Traces' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.Traces

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.mem_run_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.mem_run_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_query_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_query_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.count_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.count_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.simulate_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.simulate_subset

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_silent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_silent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.closed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.closed_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.log_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.log_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged_erases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.support_simulate_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.support_simulate_subset

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.fused_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.fused_invariant

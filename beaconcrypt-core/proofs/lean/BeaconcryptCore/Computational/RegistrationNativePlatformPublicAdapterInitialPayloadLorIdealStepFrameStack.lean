-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection
/-! Generic layer composition for the ideal step frame of the initial-payload left-or-right proof.

An executable layer `h` answers the queries of an upper interface by a stateful program over a lower interface, and a lower family `g` interprets that lower interface statefully over `ProbComp`. `stack h g` flattens the two into one stateful `ProbComp` family on the pair of states, and `stack_run` shows that simulating a whole program with the flattened family is exactly the nested simulation. Several such flattenings stacked on top of each other give the single handler family to which the masked projection lemma applies.

Two kinds of per-query facts compose through `stack`. A congruence (`Congruent`, `LayerCongruent`) says that, on the queries satisfying an admissibility predicate, the projected one-query law depends on the state only through a projection; for a layer it also says that every lower query it issues is admissible for the lower family. A preservation fact (`Preserves`, `LayerPreserves`) says that an invariant of the state survives every supported one-query outcome. `stack_congruent` and `stack_preserves` derive the flattened facts from the layer facts and the lower facts, through the whole lower simulation of the issued program (`program_congruent`, `program_preserves`). All statements are exact equalities or support facts; nothing probabilistic or cryptographic is assumed. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
variable {ι κ S T V W : Type} {upper : OracleSpec.{0,0} ι} {lower : OracleSpec.{0,0} κ}

/-- Flatten an executable upper layer over a stateful lower `ProbComp` interpretation. -/
noncomputable def stack (h : QueryImpl upper (StateT S (OracleComp lower))) (g : QueryImpl lower (StateT T ProbComp)) :
    QueryImpl upper (StateT (S × T) ProbComp) :=
  fun query state => (fun result => (result.1.1, (result.1.2, result.2))) <$> (simulateQ g ((h query).run state.1)).run state.2

/-- One flattened query is the lower simulation of the layer's issued program, reassociated. -/
theorem stack_apply (h : QueryImpl upper (StateT S (OracleComp lower))) (g : QueryImpl lower (StateT T ProbComp))
    (query : ι) (state : S × T) :
    (stack h g query).run state =
      (fun result => (result.1.1, (result.1.2, result.2))) <$> (simulateQ g ((h query).run state.1)).run state.2 := rfl

/-- Simulating a whole program with the flattened family is the nested simulation. -/
theorem stack_run {α : Type} (h : QueryImpl upper (StateT S (OracleComp lower))) (g : QueryImpl lower (StateT T ProbComp))
    (prog : OracleComp upper α) (s : S) (t : T) :
    (simulateQ (stack h g) prog).run (s, t) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$> (simulateQ g ((simulateQ h prog).run s)).run t := by
  induction prog using OracleComp.inductionOn generalizing s t with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, stack_apply, bind_map_left, map_bind]
    refine bind_congr fun result => ?_
    exact ih result.1.1 result.1.2 result.2

/-- Exact projected congruence of a lower family on its admissible queries. -/
def Congruent (g : QueryImpl lower (StateT T ProbComp)) (p : T → W) (ok : κ → Prop) : Prop :=
  ∀ query, ok query → ∀ t t', p t = p t' → Prod.map id p <$> (g query).run t = Prod.map id p <$> (g query).run t'

/-- Exact projected congruence of an executable layer on its admissible queries, together with admissibility of every lower query it issues. -/
def LayerCongruent (h : QueryImpl upper (StateT S (OracleComp lower))) (p : S → V) (ok : ι → Prop) (low : κ → Prop) : Prop :=
  ∀ query, ok query → ∀ s s', p s = p s' →
    Prod.map id p <$> (h query).run s = Prod.map id p <$> (h query).run s' ∧ AllQueriesSatisfy ((h query).run s) low

/-- Admissibility of every issued query survives mapping the result. -/
theorem map_safe {α β : Type} (f : α → β) (work : OracleComp lower α) (low : κ → Prop)
    (safe : AllQueriesSatisfy work low) : AllQueriesSatisfy (f <$> work) low :=
  (isQueryBound_map_iff work f () _ _).mpr safe

/-- Admissibility of every issued query of a mapped program is admissibility of the program. -/
theorem map_safe_iff {α β : Type} (f : α → β) (work : OracleComp lower α) (low : κ → Prop) :
    AllQueriesSatisfy (f <$> work) low ↔ AllQueriesSatisfy work low :=
  isQueryBound_map_iff work f () _ _

/-- Every program satisfies the trivial admissibility predicate. -/
theorem true_safe {α : Type} (work : OracleComp lower α) : AllQueriesSatisfy work (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih => exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, ih⟩

/-- A stateless interpretation issues only admissible lower queries when it does so on every admissible upper query of the program. -/
theorem simulate_safe {α : Type} (impl : QueryImpl upper (OracleComp lower)) (ok : ι → Prop) (low : κ → Prop)
    (step : ∀ query, ok query → AllQueriesSatisfy (impl query) low) (prog : OracleComp upper α)
    (safe : AllQueriesSatisfy prog ok) : AllQueriesSatisfy (simulateQ impl prog) low := by
  induction prog using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    obtain ⟨admissible, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (step query admissible) fun answer => ih answer (later answer)

/-- A stateful interpretation issues only admissible lower queries when it does so on every admissible upper query of the program, from every state. -/
theorem simulate_run_safe {α : Type} (impl : QueryImpl upper (StateT S (OracleComp lower))) (ok : ι → Prop)
    (low : κ → Prop) (step : ∀ query, ok query → ∀ s, AllQueriesSatisfy ((impl query).run s) low)
    (prog : OracleComp upper α) (safe : AllQueriesSatisfy prog ok) (s : S) :
    AllQueriesSatisfy ((simulateQ impl prog).run s) low := by
  induction prog using OracleComp.inductionOn generalizing s with
  | pure value => trivial
  | query_bind query next ih =>
    obtain ⟨admissible, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (step query admissible s) fun result => ih result.1 (later result.1) result.2

/-- Congruence of a lower family extends to every admissible whole program. -/
theorem program_congruent {α : Type} {g : QueryImpl lower (StateT T ProbComp)} {p : T → W} {ok : κ → Prop}
    (hg : Congruent g p ok) (prog : OracleComp lower α) (safe : AllQueriesSatisfy prog ok) (t t' : T)
    (same : p t = p t') :
    Prod.map id p <$> (simulateQ g prog).run t = Prod.map id p <$> (simulateQ g prog).run t' := by
  classical
  induction prog using OracleComp.inductionOn generalizing t t' with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq, same]
  | query_bind query next ih =>
    obtain ⟨admissible, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
    let rep : W → T := fun w => if found : ∃ x, p x = w then found.choose else t
    have rep_spec : ∀ x, p (rep (p x)) = p x := by
      intro x
      have found : ∃ y, p y = p x := ⟨x, rfl⟩
      simp only [rep, found, dite_true]
      exact found.choose_spec
    let G : lower.Range query → W → ProbComp (α × W) := fun answer w =>
      Prod.map id p <$> (simulateQ g (next answer)).run (rep w)
    have factor : ∀ (answer : lower.Range query) (x : T),
        Prod.map id p <$> (simulateQ g (next answer)).run x = G answer (p x) := fun answer x =>
      ih answer (later answer) x (rep (p x)) (rep_spec x).symm
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have left : ((g query).run t >>= fun result => Prod.map id p <$> (simulateQ g (next result.1)).run result.2) =
        (Prod.map id p <$> (g query).run t) >>= fun result => G result.1 result.2 := by
      rw [bind_map_left]
      exact bind_congr fun result => factor result.1 result.2
    have right : ((g query).run t' >>= fun result => Prod.map id p <$> (simulateQ g (next result.1)).run result.2) =
        (Prod.map id p <$> (g query).run t') >>= fun result => G result.1 result.2 := by
      rw [bind_map_left]
      exact bind_congr fun result => factor result.1 result.2
    rw [left, right, hg query admissible t t' same]

/-- Flattening a congruent layer over a congruent lower family gives a congruent family for the product projection. -/
theorem stack_congruent {h : QueryImpl upper (StateT S (OracleComp lower))} {g : QueryImpl lower (StateT T ProbComp)}
    {p : S → V} {q : T → W} {ok : ι → Prop} {low : κ → Prop}
    (hh : LayerCongruent h p ok low) (hg : Congruent g q low) : Congruent (stack h g) (Prod.map p q) ok := by
  rintro query admissible ⟨s, t⟩ ⟨s', t'⟩ same
  simp only [Prod.map, Prod.mk.injEq] at same
  obtain ⟨sameS, sameT⟩ := same
  obtain ⟨layer, safe⟩ := hh query admissible s s' sameS
  have expand : ∀ (x : S) (y : T), Prod.map id (Prod.map p q) <$> (stack h g query).run (x, y) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (Prod.map id q <$> (simulateQ g (Prod.map id p <$> (h query).run x)).run y) := by
    intro x y
    simp only [stack_apply, simulateQ_map, StateT.run_map, Functor.map_map]
    rfl
  rw [expand, expand, program_congruent hg _ (map_safe _ _ low safe) t t' sameT, layer]

/-- Support invariance of a lower family on its admissible queries. -/
def Preserves (g : QueryImpl lower (StateT T ProbComp)) (inv : T → Prop) (ok : κ → Prop) : Prop :=
  ∀ query, ok query → ∀ t, inv t → ∀ result ∈ support ((g query).run t), inv result.2

/-- Support invariance of an executable layer on its admissible queries, together with admissibility of every lower query it issues from an invariant state. -/
def LayerPreserves (h : QueryImpl upper (StateT S (OracleComp lower))) (inv : S → Prop) (ok : ι → Prop) (low : κ → Prop) : Prop :=
  ∀ query, ok query → ∀ s, inv s →
    AllQueriesSatisfy ((h query).run s) low ∧ ∀ result ∈ support ((h query).run s), inv result.2

/-- Support invariance of a lower family extends to every admissible whole program. -/
theorem program_preserves {α : Type} {g : QueryImpl lower (StateT T ProbComp)} {inv : T → Prop} {ok : κ → Prop}
    (hg : Preserves g inv ok) (prog : OracleComp lower α) (safe : AllQueriesSatisfy prog ok) (t : T) (start : inv t) :
    ∀ result ∈ support ((simulateQ g prog).run t), inv result.2 := by
  induction prog using OracleComp.inductionOn generalizing t with
  | pure value =>
    intro result member
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at member
    subst member
    exact start
  | query_bind query next ih =>
    obtain ⟨admissible, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
    intro result member
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind, Set.mem_iUnion,
      exists_prop] at member
    obtain ⟨first, reached, continued⟩ := member
    exact ih first.1 (later first.1) first.2 (hg query admissible t start first reached) result continued

/-- The value component of a supported lower simulation outcome is a supported outcome of the simulated program. -/
theorem simulated_value {α : Type} (g : QueryImpl lower (StateT T ProbComp)) (prog : OracleComp lower α) (t : T)
    (result : α × T) (member : result ∈ support ((simulateQ g prog).run t)) : result.1 ∈ support prog := by
  apply support_simulateQ_run'_subset g prog t
  rw [StateT.run'_eq, support_map]
  exact ⟨result, member, rfl⟩

/-- A stateless interpretation can only shrink the support: every supported simulated outcome is a supported outcome of the program, whose queries may return any answer. -/
theorem simulate_support {α : Type} (impl : QueryImpl upper (OracleComp lower)) (prog : OracleComp upper α) :
    support (simulateQ impl prog) ⊆ support prog := by
  induction prog using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]; exact fun _ member => member
  | query_bind query next ih =>
    intro result member
    simp only [simulateQ_bind, simulateQ_spec_query, support_bind, Set.mem_iUnion, exists_prop] at member ⊢
    obtain ⟨answer, -, reached⟩ := member
    exact ⟨answer, mem_support_query query answer, ih answer reached⟩

/-- Flattening a preserving layer over a preserving lower family preserves the product invariant. -/
theorem stack_preserves {h : QueryImpl upper (StateT S (OracleComp lower))} {g : QueryImpl lower (StateT T ProbComp)}
    {invS : S → Prop} {invT : T → Prop} {ok : ι → Prop} {low : κ → Prop}
    (hh : LayerPreserves h invS ok low) (hg : Preserves g invT low) :
    Preserves (stack h g) (fun state => invS state.1 ∧ invT state.2) ok := by
  rintro query admissible ⟨s, t⟩ ⟨startS, startT⟩ result member
  obtain ⟨safe, layer⟩ := hh query admissible s startS
  rw [stack_apply, support_map] at member
  obtain ⟨inner, reached, rfl⟩ := member
  exact ⟨layer inner.1 (simulated_value g _ t inner reached),
    program_preserves hg _ safe t startT inner reached⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_apply' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_apply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.Congruent' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.Congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.LayerCongruent' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.LayerCongruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.map_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.map_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.map_safe_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.map_safe_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.true_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.true_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulate_safe' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulate_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulate_run_safe' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulate_run_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.program_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.program_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.Preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.Preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.LayerPreserves' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.LayerPreserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.program_preserves' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.program_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulated_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulated_value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulate_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.simulate_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack.stack_preserves

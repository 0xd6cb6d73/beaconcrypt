-- SPDX-License-Identifier: 0BSD
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-! Generic opacity layer of the live forward-secrecy proof (no protocol definitions, VCVio only).

A `Layer` relates a handle-level interpreter `implH`, which keeps opaque references to hidden values and asks a cell oracle `cells w` of a world `w` for everything derived from them, to a byte-level interpreter `implB w` pinned to the same world: under an invariant `inv`, every single query of the handle interpreter, evaluated through the cell oracle, is the byte query up to the state projection `proj w`. `Layer.run` lifts this per-query law to every adaptive program and `Layer.game` to every sampled-world game whose byte event agrees with a world-side handle event. No whole-run equality is assumed anywhere: the only inputs are per-query laws.

`stack` flattens an interpreter over an inner stateful service into one interpreter with product state (VCVio `flattenStateT`). `Layer.stacked` builds the layer of a handle client running over a handle Word service from a world-free client naturality law (the byte client, with its replies realized in the world, is the handle client up to the state projection) and per-query laws of the Word service. `stack_lower` re-expresses a literal client stack as a generic client stack over a lowered inner service.

`track` and `stop_exact` handle protected reads at the cell-oracle level: a cell service that answers every protected query and one that stops them give the same probability to every event that is false on every run that asked a protected query, provided the two services agree on all unprotected queries. The step is exact, with no loss term. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer

/-! ### Opacity layer -/

structure Layer {ι κ : Type} (spec : OracleSpec ι) (cellSpec : OracleSpec κ) (W σh σb : Type)
    (cells : W → QueryImpl cellSpec ProbComp) (implB : W → QueryImpl spec (StateT σb ProbComp)) where
  implH : QueryImpl spec (StateT σh (OracleComp cellSpec))
  inv : σh → Prop
  proj : W → σh → σb
  preserves : ∀ w t s, inv s → ∀ y ∈ support (simulateQ (cells w) ((implH t).run s)), inv y.2
  projects : ∀ w t s, inv s →
    Prod.map id (proj w) <$> simulateQ (cells w) ((implH t).run s) = (implB w t).run (proj w s)

section LayerTheorems
variable {ι κ : Type} {spec : OracleSpec ι} {cellSpec : OracleSpec κ} {W σh σb : Type}
variable {cells : W → QueryImpl cellSpec ProbComp} {implB : W → QueryImpl spec (StateT σb ProbComp)}

theorem Layer.run (layer : Layer spec cellSpec W σh σb cells implB) (w : W) {α : Type} (oa : OracleComp spec α)
    (s : σh) (hs : layer.inv s) :
    Prod.map id (layer.proj w) <$> simulateQ (cells w) ((simulateQ layer.implH oa).run s) =
      (simulateQ (implB w) oa).run (layer.proj w s) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' ((cells w).mapStateTBase layer.implH) (implB w)
    layer.inv (layer.proj w) (layer.preserves w) (layer.projects w) oa s hs

theorem Layer.game (layer : Layer spec cellSpec W σh σb cells implB) (sample : ProbComp W) {α : Type}
    (oa : OracleComp spec α) (s : σh) (hs : layer.inv s) (eventB : α × σb → Bool) (eventH : W → α × σh → Bool)
    (agree : ∀ w x, eventB (Prod.map id (layer.proj w) x) = eventH w x) :
    (sample >>= fun w => eventB <$> (simulateQ (implB w) oa).run (layer.proj w s)) =
      (sample >>= fun w => eventH w <$> simulateQ (cells w) ((simulateQ layer.implH oa).run s)) := by
  congr 1
  funext w
  rw [← layer.run w oa s hs, Functor.map_map]
  congr 1
  funext x
  exact agree w x

end LayerTheorems

/-! ### Stacking: handle client over handle Word service -/

/-- An interpreter over an inner stateful service, flattened to one product state (VCVio `flattenStateT`). -/
def stack {ιA ιB : Type} {A : OracleSpec ιA} {B : OracleSpec ιB} {m : Type → Type} [Monad m] {σ τ : Type}
    (outer : QueryImpl A (StateT σ (OracleComp B))) (inner : QueryImpl B (StateT τ m)) :
    QueryImpl A (StateT (σ × τ) m) :=
  (inner.mapStateTBase outer).flattenStateT

theorem stack_run {ιA ιB : Type} {A : OracleSpec ιA} {B : OracleSpec ιB} {m : Type → Type} [Monad m] [LawfulMonad m]
    {σ τ : Type} (outer : QueryImpl A (StateT σ (OracleComp B))) (inner : QueryImpl B (StateT τ m))
    {α : Type} (oa : OracleComp A α) (s : σ) (q : τ) :
    (simulateQ inner ((simulateQ outer oa).run s)).run q =
      (fun z : α × (σ × τ) => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (stack outer inner) oa).run (s, q) :=
  OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT inner outer oa s q

theorem stack_apply {ιA ιB : Type} {A : OracleSpec ιA} {B : OracleSpec ιB} {m : Type → Type} [Monad m]
    {σ τ : Type} (outer : QueryImpl A (StateT σ (OracleComp B))) (inner : QueryImpl B (StateT τ m))
    (t : A.Domain) (s : σ) (q : τ) :
    (stack outer inner t).run (s, q) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ inner ((outer t).run s)).run q := rfl

section Stack
variable {ιA ιBB ιBH κ : Type} {A : OracleSpec ιA} {BB : OracleSpec ιBB} {BH : OracleSpec ιBH}
variable {C : OracleSpec κ} {W σc σcH σw σwH : Type}

/-- The stacked layer. `clientB`/`wordB w` are the byte client and the byte Word service (pinned to world `w`); `clientH`/`wordH` their handle versions; `τ w` answers a byte client request by the corresponding handle request and realizes its reply in world `w`. The client law `natural` is world-free bookkeeping (no cell query, no hidden byte); the Word law `word` is the per-query obligation of the handle Word service. -/
def Layer.stacked (cells : W → QueryImpl C ProbComp)
    (clientB : QueryImpl A (StateT σc (OracleComp BB))) (wordB : W → QueryImpl BB (StateT σw ProbComp))
    (clientH : QueryImpl A (StateT σcH (OracleComp BH))) (wordH : QueryImpl BH (StateT σwH (OracleComp C)))
    (τ : W → QueryImpl BB (OracleComp BH)) (projC : W → σcH → σc) (projW : W → σwH → σw) (invW : σwH → Prop)
    (natural : ∀ w t s, simulateQ (τ w) ((clientB t).run (projC w s)) = Prod.map id (projC w) <$> (clientH t).run s)
    (presH : ∀ w q s, invW s → ∀ y ∈ support (simulateQ (cells w) ((wordH q).run s)), invW y.2)
    (presB : ∀ w q s, invW s → ∀ y ∈ support (simulateQ (cells w) ((simulateQ wordH (τ w q)).run s)), invW y.2)
    (word : ∀ w q s, invW s →
      Prod.map id (projW w) <$> simulateQ (cells w) ((simulateQ wordH (τ w q)).run s) = (wordB w q).run (projW w s)) :
    Layer A C W (σcH × σwH) (σc × σw) cells (fun w => stack clientB (wordB w)) where
  implH := stack clientH wordH
  inv := fun s => invW s.2
  proj := fun w s => (projC w s.1, projW w s.2)
  preserves := by
    intro w t s hs y hy
    rw [stack_apply, simulateQ_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [QueryImpl.simulateQ_mapStateTBase_run] at hz
    have keep := OracleComp.simulateQ_run_preserves_inv_of_query ((cells w).mapStateTBase wordH) invW
      (fun q s hs y hy => presH w q s hs y hy) ((clientH t).run s.1) s.2 hs
    exact keep z hz
  projects := by
    intro w t s hs
    obtain ⟨sc, sw⟩ := s
    change Prod.map id (fun s : σcH × σwH => (projC w s.1, projW w s.2)) <$>
        simulateQ (cells w) ((stack clientH wordH t).run (sc, sw)) =
      (stack clientB (wordB w) t).run (projC w sc, projW w sw)
    rw [stack_apply, stack_apply]
    have lift := OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      ((cells w).mapStateTBase (fun q => simulateQ wordH (τ w q))) (wordB w) invW (projW w)
      (fun q s hs y hy => presB w q s hs y hy) (fun q s hs => word w q s hs)
      ((clientB t).run (projC w sc)) sw hs
    rw [← QueryImpl.simulateQ_mapStateTBase_run] at lift
    have composed : simulateQ (fun q => simulateQ wordH (τ w q)) ((clientB t).run (projC w sc)) =
        simulateQ wordH (simulateQ (τ w) ((clientB t).run (projC w sc))) := by
      rw [← QueryImpl.simulateQ_compose]
      rfl
    rw [composed, natural w t sc, simulateQ_map, StateT.run_map, simulateQ_map] at lift
    rw [← lift, simulateQ_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl

/-- World-free re-expression of the byte side: if the literal client is, per query and up to the state projection `proj`, the generic byte client lowered through `lower`, then the literal stack over any inner service is the generic stack over the lowered inner service (the literal client lowering laws supply `law`). -/
theorem stack_lower {ιA ιB ιB' : Type} {A : OracleSpec ιA} {B : OracleSpec ιB} {B' : OracleSpec ιB'} {σ σ' τ : Type}
    (clientLit : QueryImpl A (StateT σ (OracleComp B))) (clientG : QueryImpl A (StateT σ' (OracleComp B')))
    (lower : QueryImpl B' (OracleComp B)) (proj : σ → σ')
    (law : ∀ t s, Prod.map id proj <$> (clientLit t).run s = simulateQ lower ((clientG t).run (proj s)))
    (inner : QueryImpl B (StateT τ ProbComp)) {α : Type} (oa : OracleComp A α) (s : σ) (x : τ) :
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

end Stack

/-! ### Protected reads: stop 0 versus stop at the cell level -/

section Stop
variable {ι : Type} {spec : OracleSpec ι}

/-- Answer with `impl` and remember (sticky) whether a protected query was ever asked. -/
def track (prot : spec.Domain → Bool) (impl : QueryImpl spec ProbComp) : QueryImpl spec (StateT Bool ProbComp) :=
  fun t => StateT.mk fun b => (fun y => (y, b || prot t)) <$> impl t

private theorem track_forget (prot : spec.Domain → Bool) (impl : QueryImpl spec ProbComp) {α : Type}
    (oa : OracleComp spec α) (b : Bool) :
    Prod.fst <$> (simulateQ (track prot impl) oa).run b = simulateQ impl oa := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    simp only [track, StateT.run_mk, bind_map_left, ih]

/-- Stop-0 versus stop-`s` exactness: if `impl₀` (every protected reveal answered) and `implS` (protected reveals stopped) agree on unprotected queries, then any event that is false on every run that asked a protected query has the same probability in both. The two `zero` premises are client invariants: with every reveal answered a protected reveal puts its value into the candidate list (gate false); with protected reveals stopped the client raises its sticky flag. -/
theorem stop_exact (prot : spec.Domain → Bool) (impl₀ implS : QueryImpl spec ProbComp)
    (agree : ∀ t, prot t = false → impl₀ t = implS t) {α : Type} (work : OracleComp spec α) (event : α → Bool)
    (zero₀ : Pr{let z ← (simulateQ (track prot impl₀) work).run false}[event z.1 = true ∧ z.2 = true] = 0)
    (zeroS : Pr{let z ← (simulateQ (track prot implS) work).run false}[event z.1 = true ∧ z.2 = true] = 0) :
    Pr{let x ← simulateQ impl₀ work}[event x = true] = Pr{let x ← simulateQ implS work}[event x = true] := by
  have split : ∀ impl : QueryImpl spec ProbComp,
      Pr{let z ← (simulateQ (track prot impl) work).run false}[event z.1 = true ∧ z.2 = true] = 0 →
      Pr{let x ← simulateQ impl work}[event x = true] =
        Pr{let z ← (simulateQ (track prot impl) work).run false}[event z.1 = true ∧ ¬ z.2 = true] := by
    intro impl zero
    rw [← track_forget prot impl work false, prEvent_map]
    apply le_antisymm
    · calc Pr{let z ← (simulateQ (track prot impl) work).run false}[event z.1 = true]
          ≤ Pr{let z ← (simulateQ (track prot impl) work).run false}[(event z.1 = true ∧ ¬ z.2 = true) ∨
              (event z.1 = true ∧ z.2 = true)] :=
            prEvent_mono _ _ _ fun z h => by by_cases b : z.2 = true <;> simp_all
        _ ≤ _ + _ := prEvent_or_le _ _ _
        _ = _ := by rw [zero, add_zero]
    · exact prEvent_mono _ _ _ fun z h => h.1
  rw [split impl₀ zero₀, split implS zeroS]
  refine OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq (track prot impl₀) (track prot implS)
    (fun b => b = true) ?_ ?_ ?_ work false (fun z => event z.1 = true)
  · intro t s good q
    have hs : s = false := by simpa using good
    subst hs
    cases hp : prot t with
    | false => simp only [track, agree t hp]
    | true =>
      rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz h => h.2 (by
            simp only [track, StateT.run_mk, support_map] at hz
            obtain ⟨y, -, rfl⟩ := hz
            simp [hp])),
        prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz h => h.2 (by
            simp only [track, StateT.run_mk, support_map] at hz
            obtain ⟨y, -, rfl⟩ := hz
            simp [hp]))]
  · intro t s bad z hz
    simp only [track, StateT.run_mk, support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    simp [bad]
  · intro t s bad z hz
    simp only [track, StateT.run_mk, support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    simp [bad]

end Stop

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.game' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.stacked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.stacked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_lower' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stop_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stop_exact

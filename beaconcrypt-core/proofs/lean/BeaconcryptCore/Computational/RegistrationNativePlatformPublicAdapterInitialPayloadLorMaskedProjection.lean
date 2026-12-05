-- SPDX-License-Identifier: 0BSD
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
/-! Projected identical-until-bad for whole adaptive simulations. Two stateful handler families are observed only through a state projection `π` and a bad predicate on the projected state; an observation is masked to `none` once the projected state is bad. If bad projected states stay bad, and every single query has the same masked projected law from any two states with equal projections, then every adaptive program has the same masked projected law under either handler. The premise must compare states with equal projections and not only identical states: a per-state comparison does not determine the next projected state's continuation when the forgotten state is read later. Every projected Codex frame (`Prod.map id project <$> h.run s = Prod.map id project <$> h.run (project s)`) supplies that congruence, and `masked_projection_of_frame` takes it in that form. This is a generic composition lemma: it adds no cryptographic assumption, conditions on no successful outcome, and keeps every original coin of the good continuation. -/
open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection
variable {I σ τ : Type} {spec : OracleSpec.{0,0} I}

/-- Mask a projected output once its projected state is bad. -/
def maskOut {X : Type} (bad : τ → Prop) [DecidablePred bad] (result : X × τ) : Option (X × τ) :=
  if bad result.2 then none else some result

private theorem observe_eq {X : Type} (π : σ → τ) (bad : τ → Prop) [DecidablePred bad] (x : ProbComp (X × σ)) :
    maskOut bad <$> Prod.map id π <$> x = (fun result => maskOut bad (result.1, π result.2)) <$> x := by
  rw [Functor.map_map]
  rfl

private theorem none_of_support {X : Type} (π : σ → τ) (bad : τ → Prop) [DecidablePred bad]
    (x : ProbComp (X × σ)) (allBad : ∀ result ∈ support x, bad (π result.2)) :
    maskOut bad <$> Prod.map id π <$> x =ᵈ (pure none : ProbComp (Option (X × τ))) := by
  classical
  rw [observe_eq]
  have constant : (fun result : X × σ => maskOut bad (result.1, π result.2)) <$> x = (fun _ => none) <$> x := by
    simp only [map_eq_bind_pure_comp]
    exact bind_congr_of_forall_mem_support x fun result member => by
      simp only [Function.comp_apply, maskOut, allBad result member, ite_true]
  rw [constant]
  intro event
  rw [prEvent_map]
  by_cases holds : event none
  · rw [prEvent_const_of_lossless x (prEvent_true_eq_one x) holds]
    rw [prEvent_pure, ite_eq_left holds]
  · rw [prEvent_const_of_not x holds]
    rw [prEvent_pure, ite_eq_right holds]

private theorem bad_start {κ X : Type} (H : κ → QueryImpl spec (StateT σ ProbComp)) (π : σ → τ)
    (bad : τ → Prop) [DecidablePred bad]
    (absorb : ∀ b q s, bad (π s) → ∀ r ∈ support ((H b q).run s), bad (π r.2))
    (b : κ) (prog : OracleComp spec X) (s : σ) (start : bad (π s)) :
    maskOut bad <$> Prod.map id π <$> (simulateQ (H b) prog).run s =ᵈ (pure none : ProbComp (Option (X × τ))) :=
  none_of_support π bad _
    (forall_mem_support_simulateQ_run_of_bad (H b) (fun state => bad (π state)) (absorb b) prog start)

/-- Core projected until-bad composition for an arbitrary index family: any two handlers of the family, started from any two states with the same projection, give the same masked projected law for every adaptive program. -/
theorem masked_projection_cross {κ : Type} (H : κ → QueryImpl spec (StateT σ ProbComp)) (π : σ → τ)
    (bad : τ → Prop) [DecidablePred bad]
    (absorb : ∀ b q s, bad (π s) → ∀ r ∈ support ((H b q).run s), bad (π r.2))
    (step : ∀ b b' q s s', π s = π s' → ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H b q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H b' q).run s')
    {α : Type} (prog : OracleComp spec α) (b b' : κ) (s s' : σ) (same : π s = π s') :
    maskOut bad <$> Prod.map id π <$> (simulateQ (H b) prog).run s =ᵈ
      maskOut bad <$> Prod.map id π <$> (simulateQ (H b') prog).run s' := by
  classical
  induction prog using OracleComp.inductionOn generalizing b b' s s' with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq, same]
    exact EvalDistEq.rfl
  | query_bind t k ih =>
    by_cases start : bad (π s)
    · exact (bad_start H π bad absorb b _ s start).trans
        (bad_start H π bad absorb b' _ s' (same ▸ start)).symm
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    let key : spec.Range t × σ → Option (spec.Range t × τ) := fun r => maskOut bad (r.1, π r.2)
    let next : Option (spec.Range t × τ) → ProbComp (Option (α × τ)) := fun observed =>
      match observed with
      | none => pure none
      | some (answer, view) =>
        if exists_state : ∃ state, π state = view then
          maskOut bad <$> Prod.map id π <$> (simulateQ (H b) (k answer)).run exists_state.choose
        else pure none
    have continuation : ∀ c (r : spec.Range t × σ),
        maskOut bad <$> Prod.map id π <$> (simulateQ (H c) (k r.1)).run r.2 =ᵈ next (key r) := by
      intro c r
      by_cases ended : bad (π r.2)
      · have keyNone : key r = none := by
          simp only [key, maskOut, ended, ite_true]
        rw [keyNone]
        exact bad_start H π bad absorb c _ r.2 ended
      · have keySome : key r = some (r.1, π r.2) := by
          simp only [key, maskOut, ended, ite_false]
        have exists_state : ∃ state, π state = π r.2 := ⟨r.2, rfl⟩
        rw [keySome]
        simp only [next, exists_state, dite_true]
        exact ih r.1 c b r.2 exists_state.choose exists_state.choose_spec.symm
    have reduce : ∀ c (z : σ),
        ((H c t).run z >>= fun r => maskOut bad <$> Prod.map id π <$> (simulateQ (H c) (k r.1)).run r.2) =ᵈ
          (maskOut bad <$> Prod.map id π <$> (H c t).run z) >>= next := by
      intro c z
      rw [observe_eq, bind_map_left]
      exact EvalDistEq.bind_right _ fun r => continuation c r
    exact (reduce b s).trans (((step b b' t s s' same start).bind_left next).trans (reduce b' s').symm)

/-- Plan-shaped bit-indexed form. Per-query agreement of the two bits is required only at the same state; the congruence premise says that the masked projected one-query law of each bit depends on the state only through `π`. -/
theorem masked_projection (H : Bool → QueryImpl spec (StateT σ ProbComp)) (π : σ → τ)
    (bad : τ → Prop) [DecidablePred bad]
    (absorb : ∀ b q s, bad (π s) → ∀ r ∈ support ((H b q).run s), bad (π r.2))
    (congr : ∀ b q s s', π s = π s' → ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H b q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H b q).run s')
    (step : ∀ q s, ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H false q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H true q).run s)
    {α : Type} (prog : OracleComp spec α) (s : σ) :
    maskOut bad <$> Prod.map id π <$> (simulateQ (H false) prog).run s =ᵈ
      maskOut bad <$> Prod.map id π <$> (simulateQ (H true) prog).run s := by
  refine masked_projection_cross H π bad absorb ?_ prog false true s s rfl
  intro b b' q s s' same good
  have good' : ¬ bad (π s') := same ▸ good
  refine (congr b q s s' same good).trans ?_
  cases b <;> cases b'
  · exact EvalDistEq.rfl
  · exact step q s' good'
  · exact (step q s' good').symm
  · exact EvalDistEq.rfl

/-- Frame-shaped form: congruence is supplied by a projected self-frame `Prod.map id π <$> (H b q).run s =ᵈ Prod.map id π <$> (H b q).run (ρ s)`, where the representative `ρ` is determined by the projection, as for the existing Codex `project` frames (`ρ = π = project`). -/
theorem masked_projection_of_frame (H : Bool → QueryImpl spec (StateT σ ProbComp)) (π : σ → τ) (ρ : σ → σ)
    (bad : τ → Prop) [DecidablePred bad]
    (canonical : ∀ s s', π s = π s' → ρ s = ρ s')
    (frame : ∀ b q s, Prod.map id π <$> (H b q).run s =ᵈ Prod.map id π <$> (H b q).run (ρ s))
    (absorb : ∀ b q s, bad (π s) → ∀ r ∈ support ((H b q).run s), bad (π r.2))
    (step : ∀ q s, ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H false q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H true q).run s)
    {α : Type} (prog : OracleComp spec α) (s : σ) :
    maskOut bad <$> Prod.map id π <$> (simulateQ (H false) prog).run s =ᵈ
      maskOut bad <$> Prod.map id π <$> (simulateQ (H true) prog).run s := by
  refine masked_projection H π bad absorb ?_ step prog s
  intro b q s s' same _
  have left := (frame b q s).map (maskOut bad)
  have right := (frame b q s').map (maskOut bad)
  rw [canonical s s' same] at left
  exact left.trans right.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.maskOut' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.maskOut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection_cross

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection_of_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection.masked_projection_of_frame

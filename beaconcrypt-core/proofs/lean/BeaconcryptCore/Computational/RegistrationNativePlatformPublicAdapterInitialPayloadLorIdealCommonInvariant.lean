-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection
/-! Invariant-restricted projected identical-until-bad for whole adaptive simulations.

This is the form of `LorMaskedProjection.masked_projection_cross` used by the ideal common law of the initial-payload left-or-right proof. The per-query comparison of the two handler families is required only from states whose projection satisfies an invariant `inv`, provided that the invariant holds at the start state and survives every supported one-query outcome from a good invariant state. The invariant is needed because some per-query comparisons are false from unreachable states: the challenge Build of the ideal family compares correctly only when no initial-key slot was recorded before the challenge was accepted, which holds in every actual run but not in an arbitrary state.

The proof is the same induction on the adaptive program as for `masked_projection_cross`, with the continuation compared only on the support of the first query (`OracleComp.EvalDistEq.bind_congr_of_support`), where the invariant is known to hold. It is a generic composition lemma: it adds no cryptographic assumption, conditions on no successful outcome and keeps every original coin of the good continuation. -/
open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonInvariant
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
variable {I σ τ : Type} {spec : OracleSpec.{0,0} I}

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

/-- Projected until-bad composition restricted to invariant states: any two handlers of the family, started from two states with the same projection whose projection satisfies the invariant, give the same masked projected law for every adaptive program, provided the per-query comparison holds from good invariant states and the invariant survives every supported outcome of a query from a good invariant state. -/
theorem masked_projection_inv {κ : Type} (H : κ → QueryImpl spec (StateT σ ProbComp)) (π : σ → τ)
    (bad : τ → Prop) [DecidablePred bad] (inv : τ → Prop)
    (absorb : ∀ b q s, bad (π s) → ∀ r ∈ support ((H b q).run s), bad (π r.2))
    (preserve : ∀ b q s, inv (π s) → ¬ bad (π s) → ∀ r ∈ support ((H b q).run s), inv (π r.2))
    (step : ∀ b b' q s s', inv (π s) → π s = π s' → ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H b q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H b' q).run s')
    {α : Type} (prog : OracleComp spec α) (b b' : κ) (s s' : σ) (start : inv (π s)) (same : π s = π s') :
    maskOut bad <$> Prod.map id π <$> (simulateQ (H b) prog).run s =ᵈ
      maskOut bad <$> Prod.map id π <$> (simulateQ (H b') prog).run s' := by
  classical
  induction prog using OracleComp.inductionOn generalizing b b' s s' with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq, same]
    exact EvalDistEq.rfl
  | query_bind t k ih =>
    by_cases ended : bad (π s)
    · exact (bad_start H π bad absorb b _ s ended).trans
        (bad_start H π bad absorb b' _ s' (same ▸ ended)).symm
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
    have continuation : ∀ c (z : σ), inv (π z) → ¬ bad (π z) → ∀ r ∈ support ((H c t).run z),
        maskOut bad <$> Prod.map id π <$> (simulateQ (H c) (k r.1)).run r.2 =ᵈ next (key r) := by
      intro c z invZ goodZ r member
      by_cases later : bad (π r.2)
      · have keyNone : key r = none := by
          simp only [key, maskOut, later, ite_true]
        rw [keyNone]
        exact bad_start H π bad absorb c _ r.2 later
      · have keySome : key r = some (r.1, π r.2) := by
          simp only [key, maskOut, later, ite_false]
        have exists_state : ∃ state, π state = π r.2 := ⟨r.2, rfl⟩
        rw [keySome]
        simp only [next, exists_state, dite_true]
        exact ih r.1 c b r.2 exists_state.choose (preserve c t z invZ goodZ r member)
          exists_state.choose_spec.symm
    have reduce : ∀ c (z : σ), inv (π z) → ¬ bad (π z) →
        ((H c t).run z >>= fun r => maskOut bad <$> Prod.map id π <$> (simulateQ (H c) (k r.1)).run r.2) =ᵈ
          (maskOut bad <$> Prod.map id π <$> (H c t).run z) >>= next := by
      intro c z invZ goodZ
      rw [observe_eq, bind_map_left]
      exact OracleComp.EvalDistEq.bind_congr_of_support _ fun r member => continuation c z invZ goodZ r member
    have invS' : inv (π s') := same ▸ start
    have goodS' : ¬ bad (π s') := same ▸ ended
    exact (reduce b s start ended).trans (((step b b' t s s' start same ended).bind_left next).trans
      (reduce b' s' invS' goodS').symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonInvariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonInvariant.masked_projection_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonInvariant.masked_projection_inv

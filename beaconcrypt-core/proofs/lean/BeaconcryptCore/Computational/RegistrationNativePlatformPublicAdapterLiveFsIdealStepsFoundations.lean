-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject
/-! Reachable-state masked composition and the exact record projection. The original handler is unchanged; representatives are chosen among reachable states and supported continuations preserve that invariant. Both mode-P transcripts and the hidden bit are erased, while every other client field and the approved counter/Word/replay projection remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
variable {ι σ τ : Type} {spec : OracleSpec ι}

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
theorem masked_projection_cross_on {κ : Type} (H : κ → QueryImpl spec (StateT σ ProbComp)) (π : σ → τ)
    (bad : τ → Prop) [DecidablePred bad] (Inv : σ → Prop)
    (closed : ∀ b q s, Inv s → ∀ r ∈ support ((H b q).run s), Inv r.2)
    (absorb : ∀ b q s, bad (π s) → ∀ r ∈ support ((H b q).run s), bad (π r.2))
    (step : ∀ b b' q s s', Inv s → Inv s' → π s = π s' → ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H b q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H b' q).run s')
    {α : Type} (prog : OracleComp spec α) (b b' : κ) (s s' : σ) (held : Inv s) (held' : Inv s') (same : π s = π s') :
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
        if exists_state : ∃ state, Inv state ∧ π state = view then
          maskOut bad <$> Prod.map id π <$> (simulateQ (H b) (k answer)).run exists_state.choose
        else pure none
    have continuation : ∀ c (r : spec.Range t × σ), Inv r.2 →
        maskOut bad <$> Prod.map id π <$> (simulateQ (H c) (k r.1)).run r.2 =ᵈ next (key r) := by
      intro c r valid
      by_cases ended : bad (π r.2)
      · have keyNone : key r = none := by
          simp only [key, maskOut, ended, ite_true]
        rw [keyNone]
        exact bad_start H π bad absorb c _ r.2 ended
      · have keySome : key r = some (r.1, π r.2) := by
          simp only [key, maskOut, ended, ite_false]
        have exists_state : ∃ state, Inv state ∧ π state = π r.2 := ⟨r.2, valid, rfl⟩
        rw [keySome]
        simp only [next, exists_state, _root_.dite_true]
        exact ih r.1 c b r.2 exists_state.choose valid exists_state.choose_spec.1 exists_state.choose_spec.2.symm
    have reduce : ∀ c (z : σ), Inv z →
        ((H c t).run z >>= fun r => maskOut bad <$> Prod.map id π <$> (simulateQ (H c) (k r.1)).run r.2) =ᵈ
          (maskOut bad <$> Prod.map id π <$> (H c t).run z) >>= next := by
      intro c z valid
      rw [observe_eq, bind_map_left]
      exact OracleComp.EvalDistEq.bind_congr_of_support _ fun r member =>
        continuation c r (closed c t z valid r member)
    exact (reduce b s held).trans (((step b b' t s s' held held' same start).bind_left next).trans (reduce b' s' held').symm)

/-- The bit-indexed masked composition only needs congruence and bit agreement at invariant states. -/
theorem masked_projection_on (H : Bool → QueryImpl spec (StateT σ ProbComp)) (π : σ → τ)
    (bad : τ → Prop) [DecidablePred bad] (Inv : σ → Prop)
    (closed : ∀ b q s, Inv s → ∀ r ∈ support ((H b q).run s), Inv r.2)
    (absorb : ∀ b q s, bad (π s) → ∀ r ∈ support ((H b q).run s), bad (π r.2))
    (congr : ∀ b q s s', Inv s → Inv s' → π s = π s' → ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H b q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H b q).run s')
    (step : ∀ q s, Inv s → ¬ bad (π s) →
      maskOut bad <$> Prod.map id π <$> (H false q).run s =ᵈ maskOut bad <$> Prod.map id π <$> (H true q).run s)
    {α : Type} (prog : OracleComp spec α) (s : σ) (held : Inv s) :
    maskOut bad <$> Prod.map id π <$> (simulateQ (H false) prog).run s =ᵈ
      maskOut bad <$> Prod.map id π <$> (simulateQ (H true) prog).run s := by
  refine masked_projection_cross_on H π bad Inv closed absorb ?_ prog false true s s held held rfl
  intro b b' q s s' valid valid' same good
  have good' : ¬ bad (π s') := same ▸ good
  refine (congr b q s s' valid valid' same good).trans ?_
  cases b <;> cases b'
  · exact EvalDistEq.rfl
  · exact step q s' valid' good'
  · exact (step q s' valid' good').symm
  · exact EvalDistEq.rfl

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VQuery)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts countStamp)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

-- The intended public projection retains every client field except the hidden bit and both raw transcripts.
def clientView (g : StateG CellService.Handle source KemSK) :=
  (g.flag, g.ledger.ledger.test.map (fun t => (t.first, t.count)),
    g.ledger.transcript.map RegistrationNativeLedgerHiding.view,
    g.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P),
    g.ledger.ledger.fresh, g.roots, g.snapshots, g.history)

def wordProjection (direction : Direction) (position : Nat)
    (x : State n source P KemSK × (Nat × (RandomState × Counts))) :=
  stampedStateProjection List.length direction position (x.1, x.2.1, x.2.2.2, x.2.2.1)

def piR (direction : Direction) (position : Nat) (s : FlatState n source P KemSK) :=
  (clientView s.1.1, wordProjection direction position s.1.2, s.2)

abbrev TauR (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  ViewType (piR (n := n) (source := source) (P := P) (KemSK := KemSK) .serverToBeacon 0)

def badR (tau : TauR n source P KemSK) : Prop :=
  tau.1.1 = true ∨ tau.2.2 = true ∨ 2 ≤ (tau.1.2.1.map Prod.snd).getD 0

instance badR_decidable (tau : TauR n source P KemSK) : Decidable (badR tau) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

-- The record state set is the closure of the actual unchanged handler under both bits.
inductive ReachR {ι S : Type} {spec : OracleSpec ι}
    (H : Bool → QueryImpl spec (StateT S ProbComp)) (initial : S) : S → Prop
  | init : ReachR H initial initial
  | step (b : Bool) (q : spec.Domain) (s : S) (r : spec.Range q × S) :
      ReachR H initial s → r ∈ support ((H b q).run s) → ReachR H initial r.2

/-- Equality of the projected client is exactly equality of its kept fields and both mode-P transcript views. -/
theorem client_fields (left right : StateG CellService.Handle source KemSK)
    (same : clientView left = clientView right) :
    left.flag = right.flag ∧
      left.ledger.ledger.test.map (fun t => (t.first, t.count)) = right.ledger.ledger.test.map (fun t => (t.first, t.count)) ∧
      left.ledger.transcript.map RegistrationNativeLedgerHiding.view = right.ledger.transcript.map RegistrationNativeLedgerHiding.view ∧
      PqxdhDeploymentTranscript.SameView left.ledger.ledger.transcript right.ledger.ledger.transcript ∧
      left.ledger.ledger.fresh = right.ledger.ledger.fresh ∧ left.roots = right.roots ∧
      left.snapshots = right.snapshots ∧ left.history = right.history := by
  simpa only [clientView, Prod.mk.injEq, PqxdhDeploymentTranscript.SameView] using same

/-- The full projection preserves the client, the approved Word projection and the outer escape bit jointly. -/
theorem piR_fields (direction : Direction) (position : Nat) (left right : FlatState n source P KemSK)
    (same : piR direction position left = piR direction position right) :
    clientView left.1.1 = clientView right.1.1 ∧
      wordProjection direction position left.1.2 = wordProjection direction position right.1.2 ∧ left.2 = right.2 := by
  simpa only [piR, Prod.mk.injEq] using same

/-- The original state is bad after a stop, escape or second attempted test. -/
def badState (before : FlatState n source P KemSK) : Prop :=
  before.1.1.flag = true ∨ before.2 = true ∨
    2 ≤ (before.1.1.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.count).getD 0

/-- The original bad predicate factors through the actual record projection. -/
theorem bad_factors (direction : Direction) (position : Nat) (before : FlatState n source P KemSK) :
    badR (piR direction position before) ↔ badState before := by
  simp only [badR, piR, clientView, badState, Option.map_map, Function.comp_def]

/-- The actual reached-state constructor supplies invariant closure without a caller certificate. -/
theorem reach_closed {j S : Type} {queries : OracleSpec j}
    (H : Bool → QueryImpl queries (StateT S ProbComp)) (initial : S)
    (b : Bool) (q : queries.Domain) (before : S) (held : ReachR H initial before)
    (result : queries.Range q × S) (reached : result ∈ support ((H b q).run before)) :
    ReachR H initial result.2 := ReachR.step b q before result held reached

/-- The actual selected/known seal counters form the approved stamp used by the Word erasure interface. -/
theorem count_class : ClassDependent countStamp :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.count_class

/-- The accepted generic lower-state map only swaps counters and random state and forgets the local known-key observation. -/
abbrev liftLower := RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.liftLower

/-- The exact one-query counted/stamped bridge retains every underlying result. -/
abbrev paired_counted := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.paired_counted

/-- The unpaired counter-last handler is exactly the original stamp-first handler under the lower pair swap. -/
theorem counted_stamped (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (before : RandomState × Counts) :
    (countedCtx decode crypto query).run before =
      Prod.map id Prod.swap <$> (stampedReduction countStamp decode crypto query).run (before.2, before.1) := by
  simp only [stampedReduction, countedCtx, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countCtx,
    StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- The exact bridge through the Known compiler retains its allocation counter. -/
abbrev known_paired := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.known_paired

/-- The lower pair swap lifts through the actual Known compiler with its same allocation counter. -/
theorem known_counted_stamped (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (query : Known.Spec.Domain) (next : Nat) (before : RandomState × Counts) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith (countedCtx decode crypto) query).run (next, before) =
      Prod.map id (Prod.map id Prod.swap) <$>
        (stampedKnownReduction countStamp decode crypto query).run (next, before.2, before.1) := by
  exact (RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.stack_lower Known.compiler
    (stampedReduction countStamp decode crypto) (countedCtx decode crypto) Prod.swap
    (fun q state => (counted_stamped decode crypto q (Prod.swap state)).symm) query next (before.2, before.1)).symm

/-- The actual Component Word bridge retains all Word, allocation, random and count state. -/
abbrev word_paired := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.word_paired

/-- The direct count/stamp pair swap lifts through the complete actual Component Word, retaining the reached Word and allocation counter. -/
theorem word_counted_stamped {E J : Type} {base : OracleSpec J}
    [primitive : AdapterSealPrimitive.Operations] {budget : PqxdhDeploymentInterface.Budget}
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (query : VQuery) (word : State n source P KemSK) (next : Nat) (before : RandomState × Counts) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith cfg rootIndex target world stop direction position
      (countedCtx decode crypto) query).run (word, next, before) =
      (fun z => (z.1.1, z.1.2, z.2.1, Prod.swap z.2.2)) <$>
        (simulateQ (stampedKnownReduction countStamp decode crypto)
          (simulateQ (evaluateCells cfg.setup.source world stop direction position)
            ((Component.wordQueries cfg rootIndex target query).run word))).run (next, before.2, before.1) := by
  have lifted := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (stampedKnownReduction countStamp decode crypto)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.knownWith (countedCtx decode crypto))
    (Prod.map id Prod.swap) (fun q state => (known_counted_stamped decode crypto q state.1 (Prod.swap state.2)).symm)
    (simulateQ (evaluateCells cfg.setup.source world stop direction position)
      ((Component.wordQueries cfg rootIndex target query).run word)) (next, before.2, before.1)
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.serviceWith,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, QueryImpl.simulateQ_compose]
  rw [show ((next, before) : Nat × (RandomState × Counts)) = Prod.map id Prod.swap (next, before.2, before.1) from rfl,
    ← lifted, Functor.map_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_cross_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_cross_on

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_cross_on includes [
  OracleComp.EvalDistEq.bind_congr_of_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_on

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_on includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_cross_on]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.clientView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.clientView

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.clientView includes [
  BeaconcryptCore.Computational.RegistrationNativeLedgerHiding.view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordProjection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordProjection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedStateProjection]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.piR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.piR

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.piR includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.clientView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.wordProjection]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.TauR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.TauR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badR_decidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badR_decidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ReachR' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ReachR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.piR_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.piR_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors includes [
  Option.map_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reach_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reach_closed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reach_closed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ReachR.step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.count_class' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.count_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.count_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.count_class]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.liftLower' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.liftLower

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.liftLower includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.liftLower]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_counted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_counted

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.paired_counted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.paired_counted]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.counted_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.counted_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_paired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_paired

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_paired includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.known_paired]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_counted_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_counted_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_counted_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.stack_lower,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.counted_stamped]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_paired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_paired

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_paired includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.word_paired]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_counted_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_counted_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_counted_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.known_counted_stamped,
  OracleComp.map_run_simulateQ_eq_of_query_map_eq]

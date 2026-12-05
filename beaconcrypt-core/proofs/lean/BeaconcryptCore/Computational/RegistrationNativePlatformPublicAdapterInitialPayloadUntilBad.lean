-- SPDX-License-Identifier: 0BSD
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
/-! Per-query masked agreement and a monotone genuine bad flag imply complete adaptive agreement away from bad, equality of the complete masked distributions, and a one-bad-mass decision bound. The terminal observer is an arbitrary probability program, retaining actual Rust failure/default-guess behavior. This is a generic composition lemma; concrete nonce/origin probabilities are separate obligations. -/
open OracleComp OracleSpec MeasureTheory
open OracleComp.ProgramLogic.Relational
open scoped ENNReal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad
variable {I S A : Type} {spec : OracleSpec.{0,0} I}
abbrev State (S : Type) := S × Bool

def mask (result : A × State S) : Option (A × State S) := if result.2.2 then none else some result

def Agreement (left right : QueryImpl spec (StateT (State S) ProbComp)) : Prop :=
  ∀ query before, before.2 = false →
    mask <$> (left query).run before =ᵈ mask <$> (right query).run before

def Absorbing (implementation : QueryImpl spec (StateT (State S) ProbComp)) : Prop :=
  ∀ query before, before.2 = true → ∀ result ∈ support ((implementation query).run before), result.2.2 = true

private theorem masked_event {X : Type} (left right : ProbComp (X × State S))
    (same : mask <$> left =ᵈ mask <$> right) (event : X × State S → Prop) :
    Pr{let result ← left}[event result ∧ ¬result.2.2 = true] =
      Pr{let result ← right}[event result ∧ ¬result.2.2 = true] := by
  let lifted : Option (X × State S) → Prop := fun result => match result with
    | none => False
    | some actual => event actual
  have law := same.prEvent_eq lifted
  simp only [prEvent_map] at law
  have pointwise : (fun result : X × State S => lifted (mask result)) =
      (fun result => event result ∧ ¬result.2.2 = true) := by
    funext result
    obtain ⟨value, state, flag⟩ := result
    cases flag <;> simp only [mask, lifted, Bool.false_eq_true, ite_false, ite_true, not_false_eq_true, and_true, not_true_eq_false, and_false]
  rw [pointwise] at law
  exact law

variable (left right : QueryImpl spec (StateT (State S) ProbComp))
    (agreement : Agreement left right) (leftAbsorbing : Absorbing left) (rightAbsorbing : Absorbing right)

include agreement leftAbsorbing rightAbsorbing

/-- The whole original adaptive program agrees on every good final event under actual per-query masked laws. -/
theorem program_good (work : OracleComp spec A) (before : State S) (event : A × State S → Prop) :
    Pr{let result ← (simulateQ left work).run before}[event result ∧ ¬result.2.2 = true] =
      Pr{let result ← (simulateQ right work).run before}[event result ∧ ¬result.2.2 = true] := by
  apply prEvent_simulateQ_run_and_not_bad_eq left right (fun state => state.2 = true) _ leftAbsorbing rightAbsorbing work before event
  intro query current good nextEvent
  have noBad : current.2 = false := by simpa using good
  exact masked_event _ _ (agreement query current noBad) nextEvent

/-- Both actual adaptive programs have the same genuine final bad mass; it is not conditioned on a successful terminal outcome. -/
theorem program_bad (work : OracleComp spec A) (before : State S) :
    Pr{let result ← (simulateQ left work).run before}[result.2.2 = true] =
      Pr{let result ← (simulateQ right work).run before}[result.2.2 = true] := by
  apply prEvent_simulateQ_run_bad_eq left right (fun state => state.2 = true) _ leftAbsorbing rightAbsorbing work before
  intro query current good nextEvent
  have noBad : current.2 = false := by simpa using good
  exact masked_event _ _ (agreement query current noBad) nextEvent

/-- The complete original program has identical evaluated masked output/state distributions; bad continuations may retain different original coin trees. -/
theorem program_masked (work : OracleComp spec A) (before : State S) :
    mask <$> (simulateQ left work).run before =ᵈ mask <$> (simulateQ right work).run before := by
  intro event
  simp only [prEvent_map]
  conv_lhs => rw [prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (fun result => result.2.2 = true)]
  conv_rhs => rw [prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (fun result => result.2.2 = true)]
  have badPart : (fun result : A × State S => event (mask result) ∧ result.2.2 = true) =
      (fun result => event none ∧ result.2.2 = true) := by
    funext result
    obtain ⟨value, state, flag⟩ := result
    cases flag <;> simp only [mask, Bool.false_eq_true, ite_false, ite_true, and_false, and_true]
  simp only [badPart]
  have badEq : Pr{let result ← (simulateQ left work).run before}[event none ∧ result.2.2 = true] =
      Pr{let result ← (simulateQ right work).run before}[event none ∧ result.2.2 = true] := by
    by_cases selected : event none
    · simpa only [selected, true_and] using program_bad left right agreement leftAbsorbing rightAbsorbing work before
    · simp only [selected, false_and, prEvent_false]
  rw [badEq, program_good left right agreement leftAbsorbing rightAbsorbing work before]

/-- Any common probabilistic terminal decision, including default guessing on source fail/divergence, differs by at most one genuine unconditioned bad mass. -/
theorem decision_gap (work : OracleComp spec A) (before : State S) (observe : A × State S → ProbComp Bool) :
    ENNReal.absDiff
      (Pr{let decision ← ((simulateQ left work).run before >>= observe)}[decision = true])
      (Pr{let decision ← ((simulateQ right work).run before >>= observe)}[decision = true]) ≤
      Pr{let result ← (simulateQ left work).run before}[result.2.2 = true] := by
  let : MeasurableSpace (A × State S) := ⊤
  let : MeasurableSpace Bool := ⊤
  have stepAgreement : ∀ query current, ¬current.2 = true → ∀ event : spec.Range query × State S → Prop,
      Pr{let result ← (left query).run current}[event result ∧ ¬result.2.2 = true] =
        Pr{let result ← (right query).run current}[event result ∧ ¬result.2.2 = true] := by
    intro query current good event
    exact masked_event _ _ (agreement query current (by simpa using good)) event
  have entire := measureETVDist_simulateQ_run_le_prEvent_bad left right (fun state => state.2 = true)
    stepAgreement leftAbsorbing rightAbsorbing work before
  have observed := measureETVDist_bind_le ((simulateQ left work).run before) ((simulateQ right work).run before) observe Measurable.of_discrete
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  exact (measure_absDiff_apply_le_measureETVDist _ _ MeasurableSet.of_discrete).trans (observed.trans entire)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.decision_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.decision_gap

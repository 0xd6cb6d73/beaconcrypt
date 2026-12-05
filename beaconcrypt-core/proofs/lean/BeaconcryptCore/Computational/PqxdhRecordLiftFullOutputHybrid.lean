-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhComposition

/-! ENNReal accounting for the same finite whole-experiment hybrid. Actual cryptographic step bounds must be supplied by the record reduction. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputHybrid

theorem telescope (game : Nat → ProbComp Bool) (count : Nat) (loss : Fin count → ℝ≥0∞)
    (steps : ∀ index, ENNReal.ofReal ((game index.val).boolDistance (game (index.val + 1))) ≤ loss index) :
    ENNReal.ofReal ((game 0).boolDistance (game count)) ≤ ∑ index, loss index := by
  apply (ENNReal.ofReal_le_ofReal (PqxdhComposition.finiteHybridBound game count)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun index => (game index).boolDistance (game (index + 1)))
    (fun _ _ => abs_nonneg _)]
  rw [← Fin.sum_univ_eq_sum_range (fun index => ENNReal.ofReal ((game index).boolDistance (game (index + 1)))) count]
  exact Finset.sum_le_sum (fun index _ => steps index)

theorem ofReal_triangle (left middle right : ProbComp Bool) :
    ENNReal.ofReal (left.boolDistance right) ≤
      ENNReal.ofReal (left.boolDistance middle) + ENNReal.ofReal (middle.boolDistance right) := by
  calc
    _ ≤ ENNReal.ofReal (left.boolDistance middle + middle.boolDistance right) :=
      ENNReal.ofReal_le_ofReal (ProbComp.boolDistance_triangle left middle right)
    _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)

end BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputHybrid

/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputHybrid.telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputHybrid.telescope

/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputHybrid.ofReal_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputHybrid.ofReal_triangle

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.BooleanDistance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Probability arithmetic for separately constructed real-to-ideal winning and eligibility comparisons. The winning loss has coefficient one and the eligibility transfer coefficient one half. Infinite loss is handled without subtracting extended infinities. This module supplies no cryptographic comparison or whole-source execution premise. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer

theorem directions (real ideal : ProbComp Bool) (loss : ℝ≥0∞)
    (bounded : ENNReal.ofReal (real.boolDistance ideal) ≤ loss) :
    (𝒟[real] {true} ≤ 𝒟[ideal] {true} + loss) ∧
      (𝒟[ideal] {true} ≤ 𝒟[real] {true} + loss) := by
  constructor
  · exact (ProbComp.evalDist_apply_true_le_add_ofReal_boolDistance real ideal).trans
      (add_le_add le_rfl bounded)
  · have reverse := bounded
    rw [ProbComp.boolDistance_comm] at reverse
    exact (ProbComp.evalDist_apply_true_le_add_ofReal_boolDistance ideal real).trans
      (add_le_add le_rfl reverse)

theorem absolute_centered (win select loss : ℝ≥0∞) (finiteWin : win ≠ ⊤) (finiteSelect : select ≠ ⊤)
    (upper : win ≤ (2 : ℝ≥0∞)⁻¹ * select + loss)
    (lower : (2 : ℝ≥0∞)⁻¹ * select ≤ win + loss) :
    ENNReal.ofReal |win.toReal - (1 / 2 : ℝ) * select.toReal| ≤ loss := by
  by_cases finiteLoss : loss = ⊤
  · rw [finiteLoss]
    exact le_top
  · have finiteHalf : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
    have first := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top finiteHalf finiteSelect, finiteLoss⟩) upper
    have second := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finiteWin, finiteLoss⟩) lower
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top finiteHalf finiteSelect) finiteLoss, ENNReal.toReal_mul] at first
    rw [ENNReal.toReal_add finiteWin finiteLoss, ENNReal.toReal_mul] at second
    have half : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by norm_num
    rw [half] at first second
    apply (ENNReal.ofReal_le_iff_le_toReal finiteLoss).mpr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exact unconditioned centered advantage retains the eligibility comparison separately, rather than conditioning on successful source completion. -/
theorem centered (realWin realEligible idealWin idealEligible : ProbComp Bool)
    (winLoss eligibilityLoss : ℝ≥0∞)
    (winning : ENNReal.ofReal (realWin.boolDistance idealWin) ≤ winLoss)
    (eligibility : ENNReal.ofReal (realEligible.boolDistance idealEligible) ≤ eligibilityLoss)
    (fair : 𝒟[idealWin] {true} = (2 : ℝ≥0∞)⁻¹ * 𝒟[idealEligible] {true}) :
    ENNReal.ofReal |(𝒟[realWin] {true}).toReal - (1 / 2 : ℝ) * (𝒟[realEligible] {true}).toReal| ≤
      winLoss + (2 : ℝ≥0∞)⁻¹ * eligibilityLoss := by
  have win := directions realWin idealWin winLoss winning
  have eligible := directions realEligible idealEligible eligibilityLoss eligibility
  have upper : 𝒟[realWin] {true} ≤ (2 : ℝ≥0∞)⁻¹ * 𝒟[realEligible] {true} +
      (winLoss + (2 : ℝ≥0∞)⁻¹ * eligibilityLoss) := by
    have bound := win.1.trans
      (add_le_add ((le_of_eq fair).trans (mul_le_mul' le_rfl eligible.2)) le_rfl)
    simpa only [mul_add, add_assoc, add_comm, add_left_comm] using bound
  have lower : (2 : ℝ≥0∞)⁻¹ * 𝒟[realEligible] {true} ≤ 𝒟[realWin] {true} +
      (winLoss + (2 : ℝ≥0∞)⁻¹ * eligibilityLoss) := by
    have scaled := mul_le_mul' (le_refl ((2 : ℝ≥0∞)⁻¹)) eligible.1
    rw [mul_add, ← fair] at scaled
    have bound := scaled.trans (add_le_add win.2 le_rfl)
    simpa only [add_assoc] using bound
  apply absolute_centered _ _ _ _ _ upper lower
  · rw [← prEvent_eq_evalDist_singleton _ true]
    exact prEvent_ne_top _
  · rw [← prEvent_eq_evalDist_singleton _ true]
    exact prEvent_ne_top _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer.directions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer.directions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer.absolute_centered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer.absolute_centered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer.centered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer.centered

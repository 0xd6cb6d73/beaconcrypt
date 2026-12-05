-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness
import BeaconcryptCore.Computational.BooleanDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Fair-bit transport averages the two concrete bit-indexed clients and their bounds. It introduces no additional native coin query and does not identify the two event-dependent reductions or replace their individual bills by an unproved common client. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage

noncomputable def sampled (run : Bool → ProbComp Bool) : ProbComp Bool := do
  let bit ← $ᵗ Bool
  run bit

/-- Sampling the experiment's fair bit gives exactly half the mass of each bit-indexed Boolean game. -/
theorem success (run : Bool → ProbComp Bool) :
    𝒟[sampled run] {true} =
      (2 : ℝ≥0∞)⁻¹ * (𝒟[run false] {true}) + (2 : ℝ≥0∞)⁻¹ * (𝒟[run true] {true}) := by
  simp only [← prEvent_eq_evalDist_singleton]
  unfold sampled
  rw [prEvent_bind_eq_tsum]
  simp only [tsum_bool, SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat]

private theorem mass_ne_top (run : ProbComp Bool) : 𝒟[run] {true} ≠ ⊤ := by
  rw [← prEvent_eq_evalDist_singleton]
  exact prEvent_ne_top _

theorem real_success (run : Bool → ProbComp Bool) :
    (𝒟[sampled run] {true}).toReal =
      (1 / 2 : ℝ) * (𝒟[run false] {true}).toReal + (1 / 2 : ℝ) * (𝒟[run true] {true}).toReal := by
  rw [success, ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (mass_ne_top _))
    (ENNReal.mul_ne_top (by norm_num) (mass_ne_top _)), ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num

/-- The fair experiment averages the distances of its two separately constructed fixed-bit clients. -/
theorem distance (left right : Bool → ProbComp Bool) :
    (sampled left).boolDistance (sampled right) ≤
      (1 / 2 : ℝ) * ((left false).boolDistance (right false) + (left true).boolDistance (right true)) := by
  unfold ProbComp.boolDistance
  rw [real_success, real_success]
  have split (a b c d : ℝ) : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b -
      ((1 / 2 : ℝ) * c + (1 / 2 : ℝ) * d) = (1 / 2 : ℝ) * (a - c) + (1 / 2 : ℝ) * (b - d) := by ring
  rw [split]
  calc
    _ ≤ |(1 / 2 : ℝ) * ((𝒟[left false] {true}).toReal - (𝒟[right false] {true}).toReal)| +
        |(1 / 2 : ℝ) * ((𝒟[left true] {true}).toReal - (𝒟[right true] {true}).toReal)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]; norm_num; ring

/-- Extended bounds average independently; this remains valid when either concrete client has infinite loss. -/
theorem bound (left right : Bool → ProbComp Bool) (loss : Bool → ℝ≥0∞)
    (bounded : ∀ bit, ENNReal.ofReal ((left bit).boolDistance (right bit)) ≤ loss bit) :
    ENNReal.ofReal ((sampled left).boolDistance (sampled right)) ≤
      (2 : ℝ≥0∞)⁻¹ * (loss false + loss true) := by
  calc
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ((left false).boolDistance (right false) +
        (left true).boolDistance (right true))) := ENNReal.ofReal_le_ofReal (distance left right)
    _ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ((left false).boolDistance (right false)) +
        ENNReal.ofReal ((left true).boolDistance (right true))) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (show 0 ≤ (left false).boolDistance (right false) from abs_nonneg _) (show 0 ≤ (left true).boolDistance (right true) from abs_nonneg _)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _ ≤ _ := mul_le_mul le_rfl (add_le_add (bounded false) (bounded true)) zero_le zero_le

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.real_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.real_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.distance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.bound

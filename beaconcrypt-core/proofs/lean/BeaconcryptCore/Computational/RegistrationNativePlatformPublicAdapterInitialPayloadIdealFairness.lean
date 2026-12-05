-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationProbability
import VCVio.OracleComp.EvalDist.Sum
/-! Generic probability facts for the initial-payload ideal continuation. A uniform experiment-owned bit is independent of its bit-free public result; eligibility may be any event of that result, including a frozen pre-dispatch receipt retained after failure. These lemmas supply no source confidentiality or real-to-ideal equality premise. The concrete source reduction must establish its ideal public projection internally. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness

theorem coin_guess (guess : Bool) :
    Pr{let bit ← $ᵗ Bool}[guess = bit] = (2 : ℝ≥0∞)⁻¹ := by
  simpa only [eq_comm, Fintype.card_bool, Nat.cast_ofNat] using
    SampleableType.prEvent_uniformSample_eq_singleton guess

/-- Adaptive source failure need not make eligibility false: independence gives half the full eligible mass for any fixed public default guess. -/
theorem independent_guess {PublicResult : Type} (work : ProbComp PublicResult)
    (eligible : PublicResult → Prop) (guess : PublicResult → Bool) :
    Pr{let bit ← $ᵗ Bool; let result ← work}[eligible result ∧ guess result = bit] =
      (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result] := by
  classical
  rw [prEvent_bind_map_swap]
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_eq_tsum_ite work eligible, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro result
  by_cases accepted : eligible result
  · simp only [accepted, true_and, ite_true]
    rw [coin_guess]
    exact mul_comm _ _
  · simp [accepted]

/-- A local ideal public-projection proof suffices even when the private source states contain different selected plaintexts. This is an ideal-game interface; it is not a caller-supplied equality of real source executions. -/
theorem projected_guess {Private PublicResult : Type}
    (run : Bool → ProbComp Private) (view : Private → PublicResult) (common : ProbComp PublicResult)
    (same : ∀ bit, view <$> run bit =ᵈ common)
    (eligible : PublicResult → Prop) (guess : PublicResult → Bool) :
    Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (view result) ∧ guess (view result) = bit] =
      (2 : ℝ≥0∞)⁻¹ * Pr{let result ← common}[eligible result] := by
  have compared :
      Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (view result) ∧ guess (view result) = bit] =
        Pr{let bit ← $ᵗ Bool; let result ← common}[eligible result ∧ guess result = bit] := by
    apply prEvent_bind_congr_of_support
    intro bit _supported
    simpa only [prEvent_map] using
      (same bit).prEvent_eq (fun result => eligible result ∧ guess result = bit)
  exact compared.trans (independent_guess common eligible guess)

theorem projected_eligibility {Private PublicResult : Type}
    (run : Bool → ProbComp Private) (view : Private → PublicResult) (common : ProbComp PublicResult)
    (same : ∀ bit, view <$> run bit =ᵈ common) (eligible : PublicResult → Prop) :
    Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (view result)] =
      Pr{let result ← common}[eligible result] := by
  have compared :
      Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (view result)] =
        Pr{let _bit ← $ᵗ Bool; let result ← common}[eligible result] := by
    apply prEvent_bind_congr_of_support
    intro bit _supported
    simpa only [prEvent_map] using (same bit).prEvent_eq eligible
  exact compared.trans (prEvent_bind_const ($ᵗ Bool) _)

/-- The independent ideal has precisely the same eligible-mass baseline as its actual bit-indexed ideal execution. No conditioning on source success occurs. -/
theorem projected_fair {Private PublicResult : Type}
    (run : Bool → ProbComp Private) (view : Private → PublicResult) (common : ProbComp PublicResult)
    (same : ∀ bit, view <$> run bit =ᵈ common)
    (eligible : PublicResult → Prop) (guess : PublicResult → Bool) :
    Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (view result) ∧ guess (view result) = bit] =
      (2 : ℝ≥0∞)⁻¹ * Pr{let bit ← $ᵗ Bool; let result ← run bit}[eligible (view result)] := by
  rw [projected_guess run view common same eligible guess, projected_eligibility run view common same eligible]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.coin_guess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.coin_guess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.independent_guess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.independent_guess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_guess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_guess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_eligibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_eligibility

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer
import VCVio.OracleComp.EvalDist.Sum
/-! Finite private partitions preserve the complete unconditioned frozen eligibility mass. Instantiating the index with Option slot retains no-demand and failed-Build samples as an explicit component; no positive-capacity or successful-material-demand premise is needed. This is probability arithmetic, not a source target-assignment or secrecy theorem. -/
open OracleComp OracleSpec ENNReal
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition
variable {Index Result : Type} [Fintype Index]

/-- A total finite private picker partitions an unchanged event without conditioning or dropping unsuccessful source paths. -/
theorem mass (work : ProbComp Result) (event : Result → Prop) (pick : Result → Index) :
    Pr{let result ← work}[event result] =
      ∑ index, Pr{let result ← work}[event result ∧ pick result = index] := by
  classical
  rw [prEvent_eq_tsum_ite]
  have exchange : (∑ index, Pr{let result ← work}[event result ∧ pick result = index]) =
      ∑' result, ∑ index, if event result ∧ pick result = index then Pr{let value ← work}[value = result] else 0 := by
    calc
      _ = ∑ index, ∑' result, if event result ∧ pick result = index then Pr{let value ← work}[value = result] else 0 :=
        Finset.sum_congr rfl (fun index _ => prEvent_eq_tsum_ite work (fun result => event result ∧ pick result = index))
      _ = _ := by
        simpa only [tsum_fintype] using
          (ENNReal.tsum_comm (f := fun (index : Index) (result : Result) =>
            if event result ∧ pick result = index then Pr{let value ← work}[value = result] else 0))
  rw [exchange]
  apply tsum_congr
  intro result
  by_cases actual : event result <;> simp [actual]

/-- Local two-sided centered bounds sum to the full unconditioned centered advantage over the exact same eligibility event. -/
theorem centered (work : ProbComp Result) (winning eligible : Result → Prop) (pick : Result → Index)
    (loss : Index → ℝ≥0∞)
    (upper : ∀ index, Pr{let result ← work}[winning result ∧ pick result = index] ≤
      (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result ∧ pick result = index] + loss index)
    (lower : ∀ index, (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result ∧ pick result = index] ≤
      Pr{let result ← work}[winning result ∧ pick result = index] + loss index) :
    ENNReal.ofReal |(Pr{let result ← work}[winning result]).toReal -
      (1 / 2 : ℝ) * (Pr{let result ← work}[eligible result]).toReal| ≤ ∑ index, loss index := by
  have upperAll : Pr{let result ← work}[winning result] ≤
      (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result] + ∑ index, loss index := by
    rw [mass work winning pick]
    calc
      _ ≤ ∑ index, ((2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result ∧ pick result = index] + loss index) :=
        Finset.sum_le_sum (fun index _ => upper index)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← mass work eligible pick]
  have lowerAll : (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result] ≤
      Pr{let result ← work}[winning result] + ∑ index, loss index := by
    rw [mass work eligible pick, Finset.mul_sum]
    calc
      _ ≤ ∑ index, (Pr{let result ← work}[winning result ∧ pick result = index] + loss index) :=
        Finset.sum_le_sum (fun index _ => lower index)
      _ = _ := by rw [Finset.sum_add_distrib, ← mass work winning pick]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealTransfer.absolute_centered _ _ _
    (prEvent_ne_top _) (prEvent_ne_top _) upperAll lowerAll

/-- Fairness on every component, including a no-seal component, gives exactly half the original full eligible mass. -/
theorem fair (work : ProbComp Result) (winning eligible : Result → Prop) (pick : Result → Index)
    (localFair : ∀ index, Pr{let result ← work}[winning result ∧ pick result = index] =
      (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result ∧ pick result = index]) :
    Pr{let result ← work}[winning result] = (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result] := by
  rw [mass work winning pick, mass work eligible pick, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun index _ => localFair index)

/-- The no-demand component is retained with its separately proved zero loss; the total charge sums only actual one-key slot losses. -/
theorem option_centered (work : ProbComp Result) (winning eligible : Result → Prop) (pick : Result → Option Index)
    (loss : Index → ℝ≥0∞)
    (upper : ∀ index, Pr{let result ← work}[winning result ∧ pick result = index] ≤
      (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result ∧ pick result = index] + index.elim 0 loss)
    (lower : ∀ index, (2 : ℝ≥0∞)⁻¹ * Pr{let result ← work}[eligible result ∧ pick result = index] ≤
      Pr{let result ← work}[winning result ∧ pick result = index] + index.elim 0 loss) :
    ENNReal.ofReal |(Pr{let result ← work}[winning result]).toReal -
      (1 / 2 : ℝ) * (Pr{let result ← work}[eligible result]).toReal| ≤ ∑ index, loss index := by
  simpa using centered work winning eligible pick (fun index => index.elim 0 loss) upper lower

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.mass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.centered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.centered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.fair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.fair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.option_centered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition.option_centered

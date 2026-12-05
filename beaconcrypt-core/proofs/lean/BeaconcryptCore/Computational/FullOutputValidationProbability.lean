import VCVio.OracleComp.Constructions.SampleableType.Measure

set_option warningAsError true

/-! A finite candidate list hits an injective rendering of an independent uniform sample with at most one inverse-cardinality loss per slot. Repeated candidates require no distinctness assumption. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
namespace BeaconcryptCore.Computational.FullOutputValidationProbability

/-- A fixed rendered candidate has at most one uniform preimage. -/
theorem single_le {Sample Output : Type} [SampleableType Sample] [Fintype Sample]
    (render : Sample → Output) (injective : Function.Injective render) (candidate : Output) :
    Pr{let sample ← $ᵗ Sample}[candidate = render sample] ≤
      (Fintype.card Sample : ℝ≥0∞)⁻¹ := by
  classical
  by_cases existsSample : ∃ sample, candidate = render sample
  · obtain ⟨witness, rfl⟩ := existsSample
    simpa only [injective.eq_iff, eq_comm] using
      (le_of_eq (SampleableType.prEvent_uniformSample_eq_singleton witness))
  · exact (le_of_eq (prEvent_eq_zero_of_forall_not ($ᵗ Sample)
      (fun sample => candidate = render sample) (not_exists.mp existsSample))).trans zero_le

/-- The union bound counts slots, so empty lists and repeated candidates need no exceptions. -/
theorem vector_le {Sample Output : Type} [SampleableType Sample] [Fintype Sample]
    (render : Sample → Output) (injective : Function.Injective render) {count : ℕ}
    (candidates : List.Vector (Option Output) count) :
    Pr{let sample ← $ᵗ Sample}[∃ i : Fin count, candidates.get i = some (render sample)] ≤
      (count : ℝ≥0∞) * (Fintype.card Sample : ℝ≥0∞)⁻¹ := by
  classical
  have union := prEvent_exists_finset_le (Finset.univ : Finset (Fin count)) ($ᵗ Sample)
    (fun i sample => candidates.get i = some (render sample))
  refine le_trans (by simpa only [Finset.mem_univ, true_and] using union) ?_
  have singleBounds : ∀ i : Fin count, Pr{let sample ← $ᵗ Sample}[candidates.get i = some (render sample)] ≤
      (Fintype.card Sample : ℝ≥0∞)⁻¹ := by
    intro i
    cases selected : candidates.get i with
    | none => simp
    | some candidate => simpa only [Option.some.injEq] using single_le render injective candidate
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => singleBounds i)

end BeaconcryptCore.Computational.FullOutputValidationProbability

/-- info: 'BeaconcryptCore.Computational.FullOutputValidationProbability.single_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationProbability.single_le
/-- info: 'BeaconcryptCore.Computational.FullOutputValidationProbability.vector_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.FullOutputValidationProbability.vector_le

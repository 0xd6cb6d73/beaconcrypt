-- SPDX-License-Identifier: 0BSD
import VCVio.ProgramLogic.Relational.Basic
/-!
# Discrete gluing coupling for the entry-callback real coupling

Pure probability, no protocol content. Two probabilistic computations `L` and `X` whose observed projections are both pushforwards of one common computation `M` (`p <$> L = f <$> M` and `q <$> X = g <$> M`) are related by a coupling under which, almost surely, a single possible output `m` of `M` explains both projections (`p l = f m` and `q x = g m`). The coupling is the discrete gluing `μ(l, x) = Σ_m P_M(m) · P_L(l | p l = f m) · P_X(x | q x = g m)`, built as the Giry bind of the diagonal self-coupling of `M` with independent product couplings of the two fiber conditionals. The fibers of possible outputs of `M` have positive mass because uniform oracle semantics give every possible output positive mass, so the conditionals are probability measures; the two marginals are recovered by disintegrating each side along its finite support.

The later-disclosure entry-callback coupling uses this when the real entry service and the Codex service agree with the memo-side stage program only after dropping a coordinate (the entry counter or the Word root history) that is not a function of the stage result.
-/
open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
set_option warningAsError true

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue

/-- Disintegration along a finite support: binding the common measure with the fiber conditionals of the other measure recovers it, when both push forward to the same image law. -/
private theorem bind_cond_fiber {α β δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace δ]
    (μM : Measure α) (μL : Measure β) [IsFiniteMeasure μL] (f : α → δ) (p : β → δ)
    (hmap : μL.map p = μM.map f) {T : Set β} (hT : T.Finite) (hLT : ∀ᵐ l ∂μL, l ∈ T) :
    μM.bind (fun m => μL[|p ⁻¹' {f m}]) = μL := by
  classical
  ext S hS
  rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  let F : δ → ℝ≥0∞ := fun d => μL[S | p ⁻¹' {d}]
  change ∫⁻ m, F (f m) ∂μM = μL S
  rw [← lintegral_map (Measurable.of_discrete) Measurable.of_discrete, ← hmap]
  let D : Finset δ := (hT.image p).toFinset
  have hTnull : μL Tᶜ = 0 := hLT
  have hpre : (p ⁻¹' (D : Set δ))ᶜ ⊆ Tᶜ := by
    intro l hl hlT
    exact hl (by simpa [D] using ⟨l, hlT, rfl⟩)
  have hD : ∀ᵐ d ∂(μL.map p), d ∈ (D : Set δ) := by
    change (μL.map p) {d | d ∈ (D : Set δ)}ᶜ = 0
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    exact measure_mono_null hpre hTnull
  rw [← Measure.restrict_eq_self_of_ae_mem hD, lintegral_finset]
  have hterm : ∀ d ∈ D, F d * (μL.map p) {d} = (μL.restrict S).map p {d} := by
    intro d _
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.restrict_apply MeasurableSet.of_discrete]
    change μL[S | p ⁻¹' {d}] * μL (p ⁻¹' {d}) = μL (p ⁻¹' {d} ∩ S)
    rw [cond_apply MeasurableSet.of_discrete]
    by_cases h0 : μL (p ⁻¹' {d}) = 0
    · rw [h0, mul_zero]
      exact (measure_mono_null Set.inter_subset_left h0).symm
    · rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  rw [Finset.sum_congr rfl hterm, sum_measure_singleton,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm,
    measure_inter_conull (measure_mono_null hpre hTnull)]

/-- Every support point of the common computation gives a fiber of positive mass on either side. -/
private theorem fiber_pos {α β δ : Type} (M : ProbComp α) (L : ProbComp β) (f : α → δ) (p : β → δ)
    (left : p <$> L = f <$> M) {m : α} (hm : m ∈ support M) :
    letI : MeasurableSpace β := ⊤
    𝒟[L] (p ⁻¹' {f m}) ≠ 0 := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace δ := ⊤
  have h := congrArg (fun c => 𝒟[c] {f m}) left
  simp only [evalDist_map_of_discrete] at h
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at h
  rw [h]
  have hpos := (mem_support_iff_evalDist_singleton_pos M m).1 hm
  exact (lt_of_lt_of_le hpos (measure_mono (by intro a ha; simp_all))).ne'

/-- Discrete gluing coupling. If the `p`-projection of `L` and the `f`-projection of `M` have the same law, and likewise the `q`-projection of `X` and the `g`-projection of `M`, then `L` and `X` are coupled so that almost surely some possible output `m` of `M` matches both projections. The coupling first draws `m` from `M` and then draws `l` and `x` independently from the conditional laws of `L` given `p l = f m` and of `X` given `q x = g m`. -/
theorem relTriple_glue {α β γ δ ε : Type} (M : ProbComp α) (L : ProbComp β) (X : ProbComp γ)
    (f : α → δ) (p : β → δ) (g : α → ε) (q : γ → ε)
    (left : p <$> L = f <$> M) (right : q <$> X = g <$> M) :
    OracleComp.ProgramLogic.Relational.RelTriple L X
      (fun l x => ∃ m ∈ support M, p l = f m ∧ q x = g m) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace γ := ⊤
  let : MeasurableSpace δ := ⊤
  let : MeasurableSpace ε := ⊤
  have : IsProbabilityMeasure 𝒟[L] := ⟨evalDist_apply_univ_eq_one L⟩
  have : IsProbabilityMeasure 𝒟[X] := ⟨evalDist_apply_univ_eq_one X⟩
  have hmapL : 𝒟[L].map p = 𝒟[M].map f := by
    rw [← evalDist_map_of_discrete, ← evalDist_map_of_discrete, left]
  have hmapX : 𝒟[X].map q = 𝒟[M].map g := by
    rw [← evalDist_map_of_discrete, ← evalDist_map_of_discrete, right]
  have hL := bind_cond_fiber 𝒟[M] 𝒟[L] f p hmapL (PFunctor.FreeM.support_finite L)
    (OracleComp.ProgramLogic.Relational.ae_mem_support L)
  have hX := bind_cond_fiber 𝒟[M] 𝒟[X] g q hmapX (PFunctor.FreeM.support_finite X)
    (OracleComp.ProgramLogic.Relational.ae_mem_support X)
  refine OracleComp.ProgramLogic.Relational.relTriple_iff_relWP.2 ?_
  rw [OracleComp.ProgramLogic.Relational.relWP_iff_couplingPost]
  unfold OracleComp.ProgramLogic.Relational.CouplingPost
  change ExpectationWP.CouplingPost 𝒟[L] 𝒟[X] _
  rw [← hL, ← hX]
  have hinit : ExpectationWP.CouplingPost 𝒟[M] 𝒟[M] (· = ·) :=
    OracleComp.ProgramLogic.Relational.couplingPost_refl M
  refine hinit.bind_of_countable_of_ae_mem (PFunctor.FreeM.support_finite M).countable
    (PFunctor.FreeM.support_finite M).countable (PFunctor.FreeM.support_finite L).countable
    (PFunctor.FreeM.support_finite X).countable
    (OracleComp.ProgramLogic.Relational.ae_mem_support M)
    (OracleComp.ProgramLogic.Relational.ae_mem_support M) Measurable.of_discrete
    Measurable.of_discrete ?_ ?_ ?_
  · intro a _
    exact Measure.ae_smul_measure
      (ae_restrict_of_ae (OracleComp.ProgramLogic.Relational.ae_mem_support L)) _
  · intro a _
    exact Measure.ae_smul_measure
      (ae_restrict_of_ae (OracleComp.ProgramLogic.Relational.ae_mem_support X)) _
  · rintro a ha b - rfl
    have : IsProbabilityMeasure 𝒟[L][|p ⁻¹' {f a}] :=
      cond_isProbabilityMeasure (fiber_pos M L f p left ha)
    have : IsProbabilityMeasure 𝒟[X][|q ⁻¹' {g a}] :=
      cond_isProbabilityMeasure (fiber_pos M X g q right ha)
    let c := Measure.Coupling.prod 𝒟[L][|p ⁻¹' {f a}] 𝒟[X][|q ⁻¹' {g a}]
    exact ⟨c, (c.isCoupling.ae_mem_prod MeasurableSet.of_discrete MeasurableSet.of_discrete
      (ae_cond_mem MeasurableSet.of_discrete) (ae_cond_mem MeasurableSet.of_discrete)).mono
      fun z hz => ⟨a, ha, hz.1, hz.2⟩⟩

/-- The gluing coupling with any postcondition implied, for every possible output of the common computation, by the two matching projections. -/
theorem relTriple_glue_mono {α β γ δ ε : Type} (M : ProbComp α) (L : ProbComp β) (X : ProbComp γ)
    (f : α → δ) (p : β → δ) (g : α → ε) (q : γ → ε)
    (left : p <$> L = f <$> M) (right : q <$> X = g <$> M) {post : β → γ → Prop}
    (implies : ∀ m ∈ support M, ∀ l x, p l = f m → q x = g m → post l x) :
    OracleComp.ProgramLogic.Relational.RelTriple L X post :=
  OracleComp.ProgramLogic.Relational.relTriple_post_mono (relTriple_glue M L X f p g q left right)
    fun l x ⟨m, hm, hl, hx⟩ => implies m hm l x hl hx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue_mono

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue

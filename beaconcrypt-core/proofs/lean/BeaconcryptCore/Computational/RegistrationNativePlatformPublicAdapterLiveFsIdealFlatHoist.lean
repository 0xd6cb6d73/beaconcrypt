-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger

/-! A lazy first-trigger bit may be sampled before an arbitrary adaptive program when quiet queries do not use it and triggering queries leave the first phase permanently. The result retains the entire reached state. The concrete record family must supply all three one-query laws internally. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist
variable {ι S A : Type} {spec : OracleSpec ι}

/-- Once the first phase is over, the fixed and lazy families run identically. -/
theorem after_program (L : QueryImpl spec (StateT S ProbComp))
    (F : Bool → QueryImpl spec (StateT S ProbComp)) (first : S → Bool)
    (after : ∀ q s, first s = false → ∀ b,
      (L q).run s = (F b q).run s ∧
      ∀ r ∈ support ((L q).run s), first r.2 = false)
    (program : OracleComp spec A) (before : S) (done : first before = false) (bit : Bool) :
    (simulateQ L program).run before = (simulateQ (F bit) program).run before := by
  induction program using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [← (after query before done bit).1]
      exact OracleComp.bind_congr_of_forall_mem_support ((L query).run before)
        (fun result reached => ih result.1 result.2 ((after query before done bit).2 result reached))

/-- Hoist the unused fair bit across every quiet query, then use the same fixed family after the first trigger. -/
theorem hoist_first (L : QueryImpl spec (StateT S ProbComp))
    (F : Bool → QueryImpl spec (StateT S ProbComp)) (first : S → Bool)
    (trigger : spec.Domain → S → Bool)
    (after : ∀ q s, first s = false → ∀ b,
      (L q).run s = (F b q).run s ∧
      ∀ r ∈ support ((L q).run s), first r.2 = false)
    (quiet : ∀ q s, first s = true → trigger q s = false → ∀ b,
      (F b q).run s = (L q).run s ∧
      ∀ r ∈ support ((L q).run s), first r.2 = true)
    (fire : ∀ q s, first s = true → trigger q s = true →
      (L q).run s =ᵈ (($ᵗ Bool) >>= fun b => (F b q).run s) ∧
      ∀ b r, r ∈ support ((F b q).run s) → first r.2 = false)
    (program : OracleComp spec A) (before : S) (waiting : first before = true) :
    (simulateQ L program).run before =ᵈ
      (($ᵗ Bool) >>= fun b => (simulateQ (F b) program).run before) := by
  induction program using OracleComp.inductionOn generalizing before with
  | pure value =>
      simpa only [simulateQ_pure, StateT.run_pure] using
        (OracleComp.EvalDistEq.bind_const ($ᵗ Bool) (pure (value, before) : ProbComp _)).symm
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      cases fired : trigger query before with
      | false =>
          have step := OracleComp.EvalDistEq.bind_congr_of_support ((L query).run before)
            (fun result reached => ih result.1 result.2 ((quiet query before waiting fired false).2 result reached))
          refine step.trans ((OracleComp.EvalDistEq.bind_bind_swap ((L query).run before) ($ᵗ Bool)
            (fun result b => (simulateQ (F b) (next result.1)).run result.2)).trans ?_)
          apply EvalDistEq.bind_right
          intro b
          rw [(quiet query before waiting fired b).1]
      | true =>
          have step := (fire query before waiting fired).1.bind_left
            (fun result => (simulateQ L (next result.1)).run result.2)
          simp only [bind_assoc] at step
          refine step.trans ?_
          apply EvalDistEq.bind_right
          intro b
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro result reached
          rw [after_program L F first after (next result.1) result.2
            ((fire query before waiting fired).2 b result reached) b]

/-- The actual two-valued coin followed by the ledger's bit decoder is fair. -/
theorem coin_bit_uniform :
    (fun value : Fin 2 => decide (value = 1)) <$> ($ᵗ (Fin 2) : ProbComp (Fin 2)) =ᵈ
      ($ᵗ Bool : ProbComp Bool) := by
  apply SampleableType.map_uniformSample_evalDistEq_of_bijective
  constructor
  · intro a b same
    fin_cases a <;> fin_cases b <;> simp_all
  · intro b
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.after_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.after_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.hoist_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.hoist_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.coin_bit_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.coin_bit_uniform

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.after_program includes [OracleComp.bind_congr_of_forall_mem_support]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.hoist_first includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.after_program, OracleComp.EvalDistEq.bind_bind_swap]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.coin_bit_uniform includes [SampleableType.map_uniformSample_evalDistEq_of_bijective]

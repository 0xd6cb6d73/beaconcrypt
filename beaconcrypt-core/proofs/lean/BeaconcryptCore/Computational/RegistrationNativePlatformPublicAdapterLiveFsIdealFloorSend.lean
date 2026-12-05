-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore

/-! The actual chain-handle send driver keeps or advances the Server sending counter for every typed reply, including a failed seal. The argument inspects original admission and returned controls, retaining arbitrary chain and slot material without a source-kernel simulation premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete ratchet.control
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend
variable {Send Receive Material Context Output : Type}

/-- Actual send admission retains the entry and commits a counter at least as large as its original counter. -/
theorem admission (kernel : RefinedRatchet Send Receive Material) (context : Context) :
    (∃ other, RawCtxChainSend.normalBegin kernel context = .exhausted kernel other) ∨
      ∃ pending, RawCtxChainSend.normalBegin kernel context = .requested pending ∧
        pending.entry = kernel ∧ kernel.control.send_sequence.val ≤ pending.committed_control.send_sequence.val := by
  have begun := RawCtxChainSend.normalBegin_exact kernel context
  generalize RawCtxChainSend.normalBegin kernel context = start at begun ⊢
  unfold RawCtxChainSend.beginSend advance_send at begun
  by_cases top : kernel.control.send_sequence = core.num.U64.MAX
  · rw [ite_eq_left top] at begun
    simp only [SendKey.unavailable, bind_tc_ok, RustM.ok.injEq] at begun
    subst begun
    exact Or.inl ⟨_, rfl⟩
  · rw [ite_eq_right top] at begun
    obtain ⟨next, nextEq, nextVal⟩ := uscalar_add_eq_ok kernel.control.send_sequence 1#u64 (by
      have := kernel.control.send_sequence.hBounds
      simp only [core.num.U64.MAX, U64.rMax] at top
      scalar_tac)
    simp only [nextEq, bind_tc_ok] at begun
    simp only [SendKey.impl.sequence, RatchetState.impl.send_sequence,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
      bind_tc_ok, beq_self_eq_true, ite_true, RustM.ok.injEq] at begun
    subst begun
    exact Or.inr ⟨_, rfl, rfl, by simpa only using (by omega : kernel.control.send_sequence.val ≤ next.val)⟩

/-- Every possible typed send result preserves the original sending-counter lower bound. -/
theorem counter (kernel : RefinedRatchet Send Receive Material) (context : Context)
    (result : RefinedRatchet Send Receive Material × Option Output)
    (reached : result ∈ support (RawCtxChainSend.execute kernel context)) :
    kernel.control.send_sequence.val ≤ result.1.control.send_sequence.val := by
  rcases admission kernel context with ⟨other, exhausted⟩ | ⟨pending, requested, entry, advanced⟩
  · simp only [RawCtxChainSend.execute, exhausted, RawCtxChainSend.program,
      support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact le_refl _
  · simp only [RawCtxChainSend.execute, requested, RawCtxChainSend.program, mem_support_bind_iff] at reached
    obtain ⟨reply, _, sealed, _, same⟩ := reached
    simp only [support_pure, Set.mem_singleton_iff] at same
    subst result
    exact advanced

/-- The same counter law holds under arbitrary actual stateful send callbacks, retaining their entire poststate. -/
theorem counter_interpreted {State : Type}
    (implementation : QueryImpl (RawCtxChainSend.SendSpec Send Receive Material Context Output) (StateT State ProbComp))
    (kernel : RefinedRatchet Send Receive Material) (context : Context) (before : State)
    (result : (RefinedRatchet Send Receive Material × Option Output) × State)
    (reached : result ∈ support ((simulateQ implementation (RawCtxChainSend.execute kernel context)).run before)) :
    kernel.control.send_sequence.val ≤ result.1.1.control.send_sequence.val := by
  apply counter kernel context result.1
  apply OracleComp.support_simulateQ_run'_subset implementation (RawCtxChainSend.execute kernel context) before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.admission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter_interpreted

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.admission includes [BeaconcryptCore.Computational.RawCtxChainSend.normalBegin_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.admission]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter_interpreted includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSend.counter, OracleComp.support_simulateQ_run'_subset]

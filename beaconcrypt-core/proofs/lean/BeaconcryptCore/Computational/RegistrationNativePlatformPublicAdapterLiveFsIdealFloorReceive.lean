-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore

/-! The actual arbitrary-chain and slot-material receive driver retains the sending counter through cached preparation, future validation, every adaptive KDF continuation and successful or failed publication. These operational laws apply to every typed reply and supply the Server writer proof internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete ratchet.control
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive
open RawCtxChainReceive (Effect Kdf)
open RawCtxInterpretedOpening (Opening)
variable {Send Receive Material Context Plaintext : Type}

private def entry : Effect Send Receive Material Context → RefinedRatchet Send Receive Material
  | .rejected original _ => original
  | .kdfRequested pending => pending.entry
  | .openRequested pending => pending.entry

private def OpenGood (pending : Opening Send Receive Material Context) : Prop :=
  match pending.prepared with
  | .PreparedReceiveCachedCase prepared => prepared.committed_control.send_sequence = pending.entry.control.send_sequence
  | .PreparedReceiveFutureCase prepared => prepared.committed_control.send_sequence = pending.entry.control.send_sequence

private def Good : Effect Send Receive Material Context → Prop
  | .openRequested pending => OpenGood pending
  | _ => True

private theorem valid_send (original : RefinedRatchet Send Receive Material)
    (pending : PendingReceive Receive Material) (target : Std.U64)
    (valid : pending_receive_is_valid original pending target = ok true) :
    pending.committed_control.send_sequence = original.control.send_sequence := by
  by_contra different
  obtain ⟨found, foundEq⟩ := evict_oldest_receive_keys_ok original.control pending.evicted
  cases found <;>
    simp [pending_receive_is_valid, RatchetState.impl.receive_sequence,
      RatchetState.impl.send_sequence, RatchetState.receive_cache_len, different, foundEq] at valid

private theorem control_send (state : RatchetState) (target : Std.U64) (slot : Std.U8)
    (result : ReceiveFinishWithRemoval)
    (finished : finish_receive_with_removal state target slot true = ok result) :
    result.state.send_sequence = state.send_sequence := by
  by_cases capacity : 50 < state.receive_cache.len.val
  · rw [finish_receive_with_removal_over_capacity state target slot true capacity] at finished
    cases finished
    rfl
  · have valid : state.Wf := by simp only [RatchetState.Wf, SequenceCache.Wf]; omega
    by_cases live : slot.val < state.receive_cache.len.val
    · by_cases same : state.receive_cache.entries.val[slot.val]! = target
      · obtain ⟨actual, run, _, _, retained, _⟩ := finish_receive_consumed state target slot valid live same
        cases RustM.ok.inj (run.symm.trans finished)
        exact retained
      · rw [finish_receive_with_removal_mismatch state target slot true valid live same] at finished
        cases finished
        rfl
    · rw [finish_receive_with_removal_out_of_range state target slot true (by omega)] at finished
      cases finished
      rfl

private theorem resume_good (pending : Kdf Send Receive Material Context) (response : Receive × Material) :
    entry (RawCtxChainReceive.normalResume pending response) = pending.entry ∧
      Good (RawCtxChainReceive.normalResume pending response) := by
  have actual := RawCtxChainReceive.normalResume_exact pending response
  generalize effectEq : RawCtxChainReceive.normalResume pending response = effect at actual ⊢
  clear effectEq
  by_cases zero : pending.remaining = 0#u8
  · simp only [RawCtxChainReceive.resume, zero, ite_true, RawCtxChainReceive.rejected, RustM.ok.injEq] at actual
    subst effect
    exact ⟨rfl, trivial⟩
  · simp only [RawCtxChainReceive.resume, zero, ite_false] at actual
    split at actual
    · obtain ⟨advanced, advancedEq⟩ := advance_receive_target_total pending.working_control
      cases seqEq : advanced.sequence <;>
        simp only [advancedEq, seqEq, bind_tc_ok, RawCtxChainReceive.rejected] at actual
      · cases RustM.ok.inj actual
        exact ⟨rfl, trivial⟩
      · rename_i sequence
        obtain ⟨valid, validEq⟩ := pending_receive_is_valid_ok pending.entry
          { committed_control := advanced.state, final_receive_chain := response.1,
            staged_slots := pending.staged_slots, target_sequence := sequence,
            target_material := response.2, first_slot := pending.first_slot, skipped := pending.skipped,
            evicted := pending.evicted }
          pending.target
        simp only [validEq, bind_tc_ok] at actual
        split at actual
        · cases valid <;> simp only [Bool.false_eq_true, ite_false, ite_true, RustM.ok.injEq] at actual
          · subst effect
            exact ⟨rfl, trivial⟩
          · subst effect
            exact ⟨rfl, valid_send pending.entry _ pending.target validEq⟩
        · cases RustM.ok.inj actual
          exact ⟨rfl, trivial⟩
    · obtain ⟨advanced, advancedEq⟩ := advance_receive_ok pending.working_control
      cases seqEq : advanced.sequence <;> cases slotEq : advanced.slot <;>
        simp only [advancedEq, seqEq, slotEq, lift, bind_tc_ok, RawCtxChainReceive.rejected] at actual
      all_goals try (cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩)
      rename_i sequence slot
      obtain ⟨logical, logicalEq⟩ := RatchetState.receive_key_at_total advanced.state slot
      obtain ⟨nextSlot, nextSlotEq, _⟩ := uscalar_add_eq_ok
        (UScalar.cast UScalarTy.Usize pending.first_slot) (UScalar.cast UScalarTy.Usize pending.skipped)
        (by scalar_tac)
      cases logical <;> simp only [logicalEq, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.U64.Insts.CoreCmpPartialEqU64, capacity_eq_ok, nextSlotEq, bind_tc_ok,
        Bool.false_eq_true, ite_false] at actual
      all_goals try (cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩)
      repeat' first | (solve | cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩) | split at actual
      all_goals simp only [array_index_eq_ok pending.staged_slots (UScalar.cast UScalarTy.Usize slot)
        (by scalar_tac), BeaconcryptCore.core_option_is_some_eq_ok, bind_tc_ok, ite_self] at actual
      all_goals try (cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩)
      obtain ⟨skipped, skippedEq, _⟩ := uscalar_add_eq_ok pending.skipped 1#u8 (by scalar_tac)
      obtain ⟨remaining, remainingEq, _⟩ := uscalar_sub_eq_ok pending.remaining 1#u8 (by scalar_tac)
      simp only [skippedEq, remainingEq,
        array_update_eq_ok pending.staged_slots (UScalar.cast UScalarTy.Usize slot)
          (.Some ⟨sequence, response.2⟩) (by scalar_tac), bind_tc_ok] at actual
      split at actual <;> cases RustM.ok.inj actual <;> exact ⟨rfl, trivial⟩

private theorem begin_good (original : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) :
    entry (RawCtxChainReceive.normalBegin original target context) = original ∧
      Good (RawCtxChainReceive.normalBegin original target context) := by
  have actual := RawCtxChainReceive.normalBegin_exact original target context
  generalize effectEq : RawCtxChainReceive.normalBegin original target context = effect at actual ⊢
  clear effectEq
  obtain ⟨plan, planEq⟩ := plan_receive_until_total original.control target
  cases seqEq : plan.sequence <;>
    simp only [RawCtxChainReceive.beginReceive, planEq, bind_tc_ok, seqEq, RawCtxChainReceive.rejected] at actual
  · cases RustM.ok.inj actual
    exact ⟨rfl, trivial⟩
  · rename_i sequence
    split at actual
    · obtain ⟨prepared, preparedEq⟩ := prepare_cached_receive_total original sequence
      cases prepared with
      | none =>
          simp only [preparedEq, bind_tc_ok] at actual
          cases RustM.ok.inj actual
          exact ⟨rfl, trivial⟩
      | some prepared =>
          simp only [preparedEq, bind_tc_ok] at actual
          cases RustM.ok.inj actual
          have facts := prepare_cached_receive_success_inv original sequence prepared preparedEq
          exact ⟨rfl, control_send original.control sequence prepared.target_slot _ facts.finish⟩
    · obtain ⟨skipped, skippedEq, _⟩ := uscalar_sub_eq_ok plan.derivations 1#u64 (by scalar_tac)
      simp only [skippedEq, bind_tc_ok, lift, ratchet.control.capacity_eq_ok] at actual
      split_ifs at actual
      · cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩
      · cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩
      · obtain ⟨found, foundEq⟩ := ratchet.control.evict_oldest_receive_keys_ok original.control
          (UScalar.cast UScalarTy.U8 plan.evictions)
        simp only [foundEq, bind_tc_ok] at actual
        cases found with
        | none => cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩
        | some eviction =>
          obtain ⟨vacant, vacantEq⟩ := ratchet.refined.future_receive_destinations_are_vacant_ok original
            eviction.kept (UScalar.cast UScalarTy.U8 skipped)
          cases vacant <;> simp only [vacantEq, bind_tc_ok, empty_material_slots, Bool.false_eq_true,
            ite_false, ite_true] at actual <;>
            (cases RustM.ok.inj actual; exact ⟨rfl, trivial⟩)

private theorem cached_counter (original : RefinedRatchet Send Receive Material) (prepared : PreparedCachedReceive)
    (same : prepared.committed_control.send_sequence = original.control.send_sequence)
    (result : RefinedRatchet Send Receive Material)
    (published : publish_cached_receive original prepared = ok result) :
    result.control.send_sequence = original.control.send_sequence := by
  by_cases targetBound : prepared.target_slot.val < 50
  · by_cases lastBound : prepared.last_slot.val < 50
    · obtain ⟨actual, actualEq, controlEq, _, _⟩ := publish_cached_receive_exact original prepared targetBound lastBound
      cases RustM.ok.inj (actualEq.symm.trans published)
      exact controlEq ▸ same
    · simp only [publish_cached_receive, lift, capacity_eq_ok, bind_tc_ok,
        ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.target_slot ≥ UScalar.cast UScalarTy.Usize 50#u64),
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize prepared.last_slot ≥ UScalar.cast UScalarTy.Usize 50#u64)] at published
      cases RustM.ok.inj published
      rfl
  · simp only [publish_cached_receive, lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize prepared.target_slot ≥ UScalar.cast UScalarTy.Usize 50#u64)] at published
    cases RustM.ok.inj published
    rfl

private theorem future_counter (original : RefinedRatchet Send Receive Material) (prepared : PendingReceive Receive Material)
    (same : prepared.committed_control.send_sequence = original.control.send_sequence)
    (result : RefinedRatchet Send Receive Material)
    (published : publish_future_receive original prepared = ok result) :
    result.control.send_sequence = original.control.send_sequence := by
  by_cases bound : prepared.first_slot.val + prepared.skipped.val ≤ 50
  · by_cases zero : prepared.evicted.val = 0
    · obtain ⟨actual, actualEq, controlEq, _, _⟩ := publish_future_receive_exact original prepared bound zero
      cases RustM.ok.inj (actualEq.symm.trans published)
      exact controlEq ▸ same
    · obtain ⟨available, availableEq, availableVal⟩ := uscalar_sub_eq_ok
        (UScalar.cast UScalarTy.Usize 50#u64) (UScalar.cast UScalarTy.Usize prepared.first_slot) (by scalar_tac)
      obtain ⟨found, foundEq⟩ := evict_oldest_receive_keys_ok original.control prepared.evicted
      have rollback : publish_future_receive original prepared = ok original →
          result.control.send_sequence = original.control.send_sequence := by
        intro rolled
        cases RustM.ok.inj (published.symm.trans rolled)
        rfl
      cases found with
      | none =>
        apply rollback
        simp only [publish_future_receive, lift, capacity_eq_ok, bind_tc_ok,
          ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.first_slot >
            UScalar.cast UScalarTy.Usize 50#u64), availableEq,
          ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.skipped > available),
          ite_eq_left (by scalar_tac : prepared.evicted > 0#u8), foundEq]
      | some eviction =>
        by_cases kept : prepared.first_slot = eviction.kept
        · have bounded : original.control.Wf := by
            by_contra large
            rw [evict_oldest_receive_keys_of_over_capacity _ _
              (by simpa only [RatchetState.Wf, SequenceCache.Wf, not_le] using large)] at foundEq
            cases foundEq
          obtain ⟨-, -, -, -, -, sources, distinct⟩ :=
            RawCtxEvictionWindow.evict_sublist _ _ eviction bounded foundEq
          obtain ⟨actual, actualEq, controlEq, _, _⟩ := publish_future_receive_evicting_exact
            original prepared eviction bound (by omega) foundEq kept sources distinct
          cases RustM.ok.inj (actualEq.symm.trans published)
          exact controlEq ▸ same
        · apply rollback
          simp only [publish_future_receive, lift, capacity_eq_ok, bind_tc_ok,
            ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.first_slot >
              UScalar.cast UScalarTy.Usize 50#u64), availableEq,
            ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.skipped > available),
            ite_eq_left (by scalar_tac : prepared.evicted > 0#u8), foundEq,
            ite_eq_right (fun same : eviction.kept = prepared.first_slot => kept same.symm)]
  · simp only [publish_future_receive, lift, capacity_eq_ok, bind_tc_ok] at published
    by_cases firstBound : 50 < prepared.first_slot.val
    · rw [ite_eq_left (by scalar_tac)] at published
      cases RustM.ok.inj published
      rfl
    · rw [ite_eq_right (by scalar_tac)] at published
      obtain ⟨available, availableEq, availableVal⟩ := uscalar_sub_eq_ok
        (UScalar.cast UScalarTy.Usize 50#u64) (UScalar.cast UScalarTy.Usize prepared.first_slot) (by scalar_tac)
      simp only [availableEq, bind_tc_ok,
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize prepared.skipped > available)] at published
      cases RustM.ok.inj published
      rfl

private theorem finish_counter (pending : Opening Send Receive Material Context) (good : OpenGood pending)
    (reply : core.option.Option Plaintext) :
    (RawCtxChainReceive.normalFinish pending reply).1.control.send_sequence = pending.entry.control.send_sequence := by
  have actual := RawCtxChainReceive.normalFinish_exact pending reply
  cases reply with
  | none =>
      simp only [RawCtxInterpretedOpening.finish, RustM.ok.injEq] at actual
      rw [← actual]
  | some value =>
      cases preparedEq : pending.prepared with
      | PreparedReceiveCachedCase prepared =>
          obtain ⟨published, publishedEq⟩ := publish_cached_receive_ok pending.entry prepared
          simp only [RawCtxInterpretedOpening.finish, preparedEq, publishedEq, bind_tc_ok, RustM.ok.injEq] at actual
          rw [← actual]
          exact cached_counter pending.entry prepared (by simpa only [OpenGood, preparedEq] using good) published publishedEq
      | PreparedReceiveFutureCase prepared =>
          obtain ⟨published, publishedEq⟩ := publish_future_receive_ok pending.entry prepared
          simp only [RawCtxInterpretedOpening.finish, preparedEq, publishedEq, bind_tc_ok, RustM.ok.injEq] at actual
          rw [← actual]
          exact future_counter pending.entry prepared (by simpa only [OpenGood, preparedEq] using good) published publishedEq

private theorem program_counter (effect : Effect Send Receive Material Context) (good : Good effect)
    (result : RefinedRatchet Send Receive Material × core.option.Option Plaintext)
    (reached : result ∈ support (RawCtxChainReceive.program effect)) :
    result.1.control.send_sequence = (entry effect).control.send_sequence := by
  cases effectEq : effect with
  | rejected original context =>
      simp only [effectEq, RawCtxChainReceive.program, support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | openRequested pending =>
      simp only [effectEq, RawCtxChainReceive.program, mem_support_bind_iff] at reached
      obtain ⟨reply, _, same⟩ := reached
      simp only [support_pure, Set.mem_singleton_iff] at same
      subst result
      exact finish_counter pending (by simpa only [effectEq, Good] using good) reply
  | kdfRequested pending =>
      simp only [effectEq, RawCtxChainReceive.program, mem_support_bind_iff] at reached
      obtain ⟨reply, _, continued⟩ := reached
      have fields := resume_good pending reply
      exact (program_counter (RawCtxChainReceive.normalResume pending reply) fields.2 result continued).trans
        (congrArg (fun original => original.control.send_sequence) fields.1)
termination_by RawCtxChainReceive.effectRank effect
decreasing_by simpa only [effectEq] using RawCtxChainReceive.normalResume_rank pending reply

/-- Every possible typed receive result retains the original sending counter. -/
theorem counter (kernel : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context)
    (result : RefinedRatchet Send Receive Material × core.option.Option Plaintext)
    (reached : result ∈ support (RawCtxChainReceive.execute kernel target context)) :
    result.1.control.send_sequence = kernel.control.send_sequence := by
  have fields := begin_good kernel target context
  exact (program_counter _ fields.2 result reached).trans
    (congrArg (fun original => original.control.send_sequence) fields.1)

/-- Arbitrary actual stateful receive callbacks retain the same sending counter and their entire reached poststate. -/
theorem counter_interpreted {State : Type}
    (implementation : QueryImpl (RawCtxChainReceive.ReceiveSpec Send Receive Material Context Plaintext) (StateT State ProbComp))
    (kernel : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) (before : State)
    (result : (RefinedRatchet Send Receive Material × core.option.Option Plaintext) × State)
    (reached : result ∈ support ((simulateQ implementation (RawCtxChainReceive.execute kernel target context)).run before)) :
    result.1.1.control.send_sequence = kernel.control.send_sequence := by
  apply counter kernel target context result.1
  apply OracleComp.support_simulateQ_run'_subset implementation (RawCtxChainReceive.execute kernel target context) before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter_interpreted

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter includes [BeaconcryptCore.Computational.RawCtxChainReceive.normalBegin_exact, BeaconcryptCore.Computational.RawCtxChainReceive.normalResume_exact, BeaconcryptCore.Computational.RawCtxChainReceive.normalFinish_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter_interpreted includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorReceive.counter, OracleComp.support_simulateQ_run'_subset]

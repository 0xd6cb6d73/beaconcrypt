-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore

/-! The original finite receive preserves both sending fields for every typed callback and defensive publication branch. Concrete derive/send labels then retain the same chain ordinal without any final callback or source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete ratchet.control
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels
open RawCtxChainReceive (Effect Kdf)
open RawCtxInterpretedOpening (Opening)
variable {Send Receive Material Context Plaintext : Type}

/-- The two original sender fields, kept together across receive publication. -/
def SendFields (after before : RefinedRatchet Send Receive Material) : Prop :=
  after.send_chain = before.send_chain ∧ after.control.send_sequence = before.control.send_sequence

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

private theorem cached_fields (entry : RefinedRatchet Send Receive Material) (prepared : PreparedCachedReceive)
    (same : prepared.committed_control.send_sequence = entry.control.send_sequence)
    (result : RefinedRatchet Send Receive Material)
    (published : publish_cached_receive entry prepared = ok result) :
    result.send_chain = entry.send_chain ∧ result.control.send_sequence = entry.control.send_sequence := by
  by_cases targetBound : prepared.target_slot.val < 50
  · by_cases lastBound : prepared.last_slot.val < 50
    · obtain ⟨actual, actualEq, controlEq, chainEq, _⟩ := publish_cached_receive_exact entry prepared targetBound lastBound
      cases RustM.ok.inj (actualEq.symm.trans published)
      exact ⟨chainEq, controlEq ▸ same⟩
    · simp only [publish_cached_receive, lift, capacity_eq_ok, bind_tc_ok,
        ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.target_slot ≥ UScalar.cast UScalarTy.Usize 50#u64),
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize prepared.last_slot ≥ UScalar.cast UScalarTy.Usize 50#u64)] at published
      cases RustM.ok.inj published
      exact ⟨rfl, rfl⟩
  · simp only [publish_cached_receive, lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize prepared.target_slot ≥ UScalar.cast UScalarTy.Usize 50#u64)] at published
    cases RustM.ok.inj published
    exact ⟨rfl, rfl⟩

private theorem future_fields (entry : RefinedRatchet Send Receive Material) (prepared : PendingReceive Receive Material)
    (same : prepared.committed_control.send_sequence = entry.control.send_sequence)
    (result : RefinedRatchet Send Receive Material)
    (published : publish_future_receive entry prepared = ok result) :
    result.send_chain = entry.send_chain ∧ result.control.send_sequence = entry.control.send_sequence := by
  by_cases bound : prepared.first_slot.val + prepared.skipped.val ≤ 50
  · by_cases zero : prepared.evicted.val = 0
    · obtain ⟨actual, actualEq, controlEq, chainEq, _⟩ := publish_future_receive_exact entry prepared bound zero
      cases RustM.ok.inj (actualEq.symm.trans published)
      exact ⟨chainEq, controlEq ▸ same⟩
    · obtain ⟨available, availableEq, availableVal⟩ := uscalar_sub_eq_ok
        (UScalar.cast UScalarTy.Usize 50#u64) (UScalar.cast UScalarTy.Usize prepared.first_slot) (by scalar_tac)
      obtain ⟨found, foundEq⟩ := evict_oldest_receive_keys_ok entry.control prepared.evicted
      have rollback : publish_future_receive entry prepared = ok entry →
          result.send_chain = entry.send_chain ∧ result.control.send_sequence = entry.control.send_sequence := by
        intro rolled
        cases RustM.ok.inj (published.symm.trans rolled)
        exact ⟨rfl, rfl⟩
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
        · have bounded : entry.control.Wf := by
            by_contra large
            rw [evict_oldest_receive_keys_of_over_capacity _ _
              (by simpa only [RatchetState.Wf, SequenceCache.Wf, not_le] using large)] at foundEq
            cases foundEq
          obtain ⟨-, -, -, -, -, sources, distinct⟩ :=
            RawCtxEvictionWindow.evict_sublist _ _ eviction bounded foundEq
          obtain ⟨actual, actualEq, controlEq, chainEq, _⟩ := publish_future_receive_evicting_exact
            entry prepared eviction bound (by omega) foundEq kept sources distinct
          cases RustM.ok.inj (actualEq.symm.trans published)
          exact ⟨chainEq, controlEq ▸ same⟩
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
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (by scalar_tac)] at published
      obtain ⟨available, availableEq, availableVal⟩ := uscalar_sub_eq_ok
        (UScalar.cast UScalarTy.Usize 50#u64) (UScalar.cast UScalarTy.Usize prepared.first_slot) (by scalar_tac)
      simp only [availableEq, bind_tc_ok,
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize prepared.skipped > available)] at published
      cases RustM.ok.inj published
      exact ⟨rfl, rfl⟩

private theorem finish_fields (pending : Opening Send Receive Material Context) (good : OpenGood pending)
    (reply : core.option.Option Plaintext) :
    SendFields (RawCtxChainReceive.normalFinish pending reply).1 pending.entry := by
  have actual := RawCtxChainReceive.normalFinish_exact pending reply
  cases reply with
  | none =>
      simp only [RawCtxInterpretedOpening.finish, RustM.ok.injEq] at actual
      rw [← actual]
      exact ⟨rfl, rfl⟩
  | some value =>
      cases preparedEq : pending.prepared with
      | PreparedReceiveCachedCase prepared =>
          obtain ⟨published, publishedEq⟩ := publish_cached_receive_ok pending.entry prepared
          simp only [RawCtxInterpretedOpening.finish, preparedEq, publishedEq, bind_tc_ok, RustM.ok.injEq] at actual
          rw [← actual]
          exact cached_fields pending.entry prepared (by simpa only [OpenGood, preparedEq] using good) published publishedEq
      | PreparedReceiveFutureCase prepared =>
          obtain ⟨published, publishedEq⟩ := publish_future_receive_ok pending.entry prepared
          simp only [RawCtxInterpretedOpening.finish, preparedEq, publishedEq, bind_tc_ok, RustM.ok.injEq] at actual
          rw [← actual]
          exact future_fields pending.entry prepared (by simpa only [OpenGood, preparedEq] using good) published publishedEq

private theorem program_fields (effect : Effect Send Receive Material Context) (good : Good effect)
    (result : RefinedRatchet Send Receive Material × core.option.Option Plaintext)
    (reached : result ∈ support (RawCtxChainReceive.program effect)) : SendFields result.1 (entry effect) := by
  cases effectEq : effect with
  | rejected original context =>
      simp only [effectEq, RawCtxChainReceive.program, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, rfl⟩
  | openRequested pending =>
      simp only [effectEq, RawCtxChainReceive.program, mem_support_bind_iff] at reached
      obtain ⟨reply, _, same⟩ := reached
      simp only [support_pure, Set.mem_singleton_iff] at same
      subst result
      exact finish_fields pending (by simpa only [effectEq, Good] using good) reply
  | kdfRequested pending =>
      simp only [effectEq, RawCtxChainReceive.program, mem_support_bind_iff] at reached
      obtain ⟨reply, _, continued⟩ := reached
      have fields := resume_good pending reply
      have later := program_fields (RawCtxChainReceive.normalResume pending reply) fields.2 result continued
      exact ⟨later.1.trans (congrArg (fun original => original.send_chain) fields.1),
        later.2.trans (congrArg (fun original => original.control.send_sequence) fields.1)⟩
termination_by RawCtxChainReceive.effectRank effect
decreasing_by simpa only [effectEq] using RawCtxChainReceive.normalResume_rank pending reply

/-- Every original typed receive retains both sending fields, including all cached/future and rejection outcomes. -/
theorem receive_fields (kernel : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context)
    (result : RefinedRatchet Send Receive Material × core.option.Option Plaintext)
    (reached : result ∈ support (RawCtxChainReceive.execute kernel target context)) : SendFields result.1 kernel := by
  have fields := begin_good kernel target context
  have later := program_fields _ fields.2 result reached
  exact ⟨later.1.trans (congrArg (fun original => original.send_chain) fields.1),
    later.2.trans (congrArg (fun original => original.control.send_sequence) fields.1)⟩

/-- Arbitrary actual stateful receive callbacks retain the same sending fields and their full reached state. -/
theorem receive_fields_interpreted {State I : Type} {base : OracleSpec I}
    (implementation : QueryImpl (RawCtxChainReceive.ReceiveSpec Send Receive Material Context Plaintext)
      (StateT State (OracleComp base)))
    (kernel : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) (before : State)
    (result : (RefinedRatchet Send Receive Material × core.option.Option Plaintext) × State)
    (reached : result ∈ support ((simulateQ implementation (RawCtxChainReceive.execute kernel target context)).run before)) :
    SendFields result.1.1 kernel := by
  apply receive_fields kernel target context result.1
  apply OracleComp.support_simulateQ_run'_subset implementation (RawCtxChainReceive.execute kernel target context) before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

/-- The concrete opaque kernel keeps its selected-root alignment across every actual receive outcome. -/
theorem receive_at {State I : Type} {base : OracleSpec I}
    (implementation : QueryImpl (RawCtxChainReceive.ReceiveSpec
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RawCtxSelectedMessageKey.Slot Context Plaintext) (StateT State (OracleComp base)))
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (kernel : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Kernel) (target : Std.U64) (context : Context)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction kernel) (before : State)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Kernel × core.option.Option Plaintext) × State)
    (reached : result ∈ support ((simulateQ implementation (RawCtxChainReceive.execute kernel target context)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction result.1.1 := by
  have fields := receive_fields_interpreted implementation kernel target context before result reached
  unfold RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt at held ⊢
  rw [fields.1, fields.2]
  exact held

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual derive callback advances the same typed lineage for every service answer. -/
theorem derive_lineage (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (result : (ChainH × Slot) × State n source P KemSK)
    (reached : result ∈ support ((Records.derive (direction, .lineage position)).run before)) :
    result.1.1 = (direction, .lineage (position + 1)) := by
  simp only [Records.derive, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.lineage_service_step direction position actual called

/-- Derivation changes only its actual primitive accounting; every public native kernel is retained. -/
theorem derive_kernels (chain : ChainH) (before : State n source P KemSK)
    (result : (ChainH × Slot) × State n source P KemSK)
    (reached : result ∈ support ((Records.derive chain).run before)) :
    ∀ owner, kernel owner result.2.1.1 = kernel owner before.1.1 := by
  simp only [Records.derive, StateT.run, support_map] at reached
  obtain ⟨actual, _called, rfl⟩ := reached
  intro owner
  cases owner <;> rfl

/-- The original attempted-frame lift carries the same derived chain and reached Word. -/
theorem frame_derive_lineage (direction : Direction) (position : Nat) (past : Frames) (before : State n source P KemSK)
    (result : ((ChainH × Slot) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((Records.frameDerive (direction, .lineage position)).run past).run before)) :
    result.1.1.1 = (direction, .lineage (position + 1)) := by
  simp only [Records.frameDerive, Aux.nested_lift_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact derive_lineage direction position before actual called

/-- The actual concrete send labels discharge the local KDF successor condition internally. -/
theorem send_labels_successor (decode : AdaptiveCtxReceive.RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.StepSuccessor
      (Records.sendLabels (n := n) (source := source) (KemSK := KemSK) decode reserve).flattenStateT := by
  intro direction position before result reached
  change result ∈ support ((fun actual => (actual.1.1, (actual.1.2, actual.2))) <$>
    (((Records.frameDerive (direction, .lineage position)).run before.1).run before.2)) at reached
  simp only [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact frame_derive_lineage direction position before.1 before.2 actual called

/-- The original concrete record sender preserves selected-root alignment for every actual writer result. -/
theorem send_kernel_at (decode : AdaptiveCtxReceive.RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (direction : Direction) (original : Kernel) (context : RawCtxSourceSend.SealContext)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction original)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((Records.send decode reserve original context).run past).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction result.1.1.1 := by
  have actual : (result.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ (Records.sendLabels decode reserve).flattenStateT
        (RawCtxChainSend.execute original context)).run (past, before)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨result, reached, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.send_at
    (Records.sendLabels decode reserve).flattenStateT (send_labels_successor decode reserve)
    direction original context held (past, before) _ actual

/-- The original concrete record receiver also preserves that same kernel alignment unconditionally. -/
theorem receive_kernel_at (direction : Direction) (original : Kernel) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction original)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((Records.receive original target context).run past).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction result.1.1.1 := by
  have actual : (result.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ Records.receiveLabels.flattenStateT
        (RawCtxChainReceive.execute original target context)).run (past, before)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨result, reached, rfl⟩
  exact receive_at Records.receiveLabels.flattenStateT direction original target context held (past, before) _ actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.SendFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.SendFields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_fields_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_fields_interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.derive_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.derive_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.derive_kernels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.derive_kernels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.frame_derive_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.frame_derive_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_labels_successor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_labels_successor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_kernel_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_kernel_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_kernel_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_kernel_at

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.derive_lineage includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.lineage_service_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.frame_derive_lineage includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.derive_lineage]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_fields_interpreted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_fields,
  OracleComp.support_simulateQ_run'_subset]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_fields_interpreted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_labels_successor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.frame_derive_lineage]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_kernel_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.send_at,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_labels_successor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_kernel_at includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_at]

import BeaconcryptCore.PanicFreedom.Control

/-!
# Totality of the material receive loops

The extracted receive helpers terminate normally for every typed input, including malformed control states and defensive rejection paths. No cryptographic or successful-validation premise is required.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open beaconcrypt_core.ratchet.control

set_option maxHeartbeats 1000000
set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace BeaconcryptCore.PanicFreedom

/-- A loop returns normally when one iteration either finishes normally or continues normally into a state from which the loop returns normally. -/
theorem loop_step_ok {α β : Type} (body : α → RustM (ControlFlow α β)) (x : α)
    (h : (∃ y, body x = ok (.done y)) ∨ ∃ x', body x = ok (.cont x') ∧ ∃ r, loop body x' = ok r) :
    ∃ r, loop body x = ok r := by
  rcases h with ⟨y, hy⟩ | ⟨x', hx', r, hr⟩
  · exact ⟨y, by rw [loop.eq_def]; simp only [hy]⟩
  · exact ⟨r, by rw [loop.eq_def]; simp only [hx', hr]⟩

end BeaconcryptCore.PanicFreedom

namespace beaconcrypt_core.ratchet.refined

variable {SendChain ReceiveChain Material : Type}

/-- Publishing staged slots always terminates normally, even when its input window exceeds the cache capacity. -/
theorem publish_future_receive_slots_loop_ok
    (n : Nat) :
    ∀ (state : RefinedRatchet SendChain ReceiveChain Material)
      (staged : Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
      (slot left : Std.U8), left.val = n →
      ∃ result, publish_future_receive_slots_loop state staged slot left = ok result := by
  induction n with
  | zero =>
    intro state staged slot left hleft
    have hz : left = 0#u8 := by scalar_tac
    simp [publish_future_receive_slots_loop, loop.eq_def, publish_future_receive_slots_loop.body, hz]
  | succ n ih =>
    intro state staged slot left hleft
    rw [publish_future_receive_slots_loop, loop.eq_def]
    have hpos : left > 0#u8 := by scalar_tac
    simp only [publish_future_receive_slots_loop.body, hpos, ite_true, lift, capacity_eq_ok, bind_tc_ok]
    by_cases hcap : 50 ≤ slot.val
    · simp [hcap]
    · rw [ite_eq_right (by scalar_tac)]
      have hidx : (UScalar.cast UScalarTy.Usize slot).val < staged.length := by scalar_tac
      simp only [Array.index_mut_usize, array_index_eq_ok staged _ hidx, bind_tc_ok, core.option.Option.take]
      simp only [Std.core.option.Option.take, massert, ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize slot < 50#usize), bind_tc_ok, array_index_eq_ok state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac)]
      dsimp! only
      rw [array_update_eq_ok _ _ _ (by scalar_tac)]
      obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
      obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
      simp only [hslot, hnext, bind_tc_ok]
      simp! only [publish_future_receive_slots_loop, publish_future_receive_slots_loop.body, lift, capacity_eq_ok, bind_tc_ok, Array.index_mut_usize, core.option.Option.take, Std.core.option.Option.take, massert] at ih
      exact ih _ _ _ _ (by scalar_tac)

/-- The publication wrapper has no additional preconditions. -/
theorem publish_future_receive_slots_ok
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (staged : Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
    (slot left : Std.U8) :
    ∃ result, publish_future_receive_slots state staged slot left = ok result := by
  exact publish_future_receive_slots_loop_ok left.val state staged slot left rfl

/-- Empty-slot validation terminates normally for every window. -/
theorem refined_receive_slots_are_empty_loop_ok
    (state : RefinedRatchet SendChain ReceiveChain Material) (n : Nat) :
    ∀ (slot left : Std.U8), left.val = n →
      ∃ result, refined_receive_slots_are_empty_loop state slot left = ok result := by
  induction n with
  | zero =>
    intro slot left hleft
    simp [refined_receive_slots_are_empty_loop, loop.eq_def, refined_receive_slots_are_empty_loop.body, show left = 0#u8 by scalar_tac]
  | succ n ih =>
    intro slot left hleft
    rw [refined_receive_slots_are_empty_loop, loop.eq_def]
    simp only [refined_receive_slots_are_empty_loop.body, ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, bind_tc_ok]
    by_cases hcap : 50 ≤ slot.val
    · simp [hcap]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [array_index_eq_ok state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), BeaconcryptCore.core_option_is_some_eq_ok, bind_tc_ok]
      by_cases hsome : Std.core.option.Option.is_some (state.receive_slots.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac)) = true
      · exact ⟨false, by simp only [ite_eq_left hsome]⟩
      · rw [ite_eq_right hsome]
        obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
        obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
        simpa only [refined_receive_slots_are_empty_loop, refined_receive_slots_are_empty_loop.body, lift, capacity_eq_ok, BeaconcryptCore.core_option_is_some_eq_ok, hslot, hnext, bind_tc_ok] using ih slot' left' (by scalar_tac)

/-- Empty-slot validation is total on arbitrary typed states. -/
theorem refined_receive_slots_are_empty_ok
    (state : RefinedRatchet SendChain ReceiveChain Material) (slot left : Std.U8) :
    ∃ result, refined_receive_slots_are_empty state slot left = ok result := by
  exact refined_receive_slots_are_empty_loop_ok state left.val slot left rfl

/-- Comparing optional sequence numbers has no failing branch. -/
theorem optional_sequence_eq_ok (a b : core.option.Option Std.U64) :
    ∃ result, core.option.Option.Insts.CoreCmpPartialEqOption.eq core.U64.Insts.CoreCmpPartialEqU64 a b = ok result := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64]

/-- Prefix validation terminates normally for arbitrary logical states and windows. -/
theorem receive_control_prefix_matches_loop_ok
    (entry committed : ratchet.control.RatchetState) (n : Nat) :
    ∀ (slot left : Std.U8), left.val = n →
      ∃ result, receive_control_prefix_matches_loop entry committed slot left = ok result := by
  induction n with
  | zero =>
    intro slot left hleft
    simp [receive_control_prefix_matches_loop, loop.eq_def, receive_control_prefix_matches_loop.body, show left = 0#u8 by scalar_tac]
  | succ n ih =>
    intro slot left hleft
    rw [receive_control_prefix_matches_loop, loop.eq_def]
    simp only [receive_control_prefix_matches_loop.body, ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, bind_tc_ok]
    by_cases hcap : 50 ≤ slot.val
    · simp [hcap]
    · rw [ite_eq_right (by scalar_tac)]
      obtain ⟨a, ha⟩ := RatchetState.receive_key_at_total entry slot
      obtain ⟨b, hb⟩ := RatchetState.receive_key_at_total committed slot
      obtain ⟨same, hsame⟩ := optional_sequence_eq_ok a b
      obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
      obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
      obtain ⟨result, hresult⟩ := ih slot' left' (by scalar_tac)
      simp only [receive_control_prefix_matches_loop, receive_control_prefix_matches_loop.body, lift, capacity_eq_ok, bind_tc_ok] at hresult
      cases same <;> simp only [ha, hb, hsame, hslot, hnext, bind_tc_ok, Bool.false_eq_true, ite_false, ite_true, hresult, RustM.ok.injEq, exists_eq']

/-- Prefix validation is total on arbitrary typed states. -/
theorem receive_control_prefix_matches_ok
    (entry committed : ratchet.control.RatchetState) (slot left : Std.U8) :
    ∃ result, receive_control_prefix_matches entry committed slot left = ok result := by
  exact receive_control_prefix_matches_loop_ok entry committed left.val slot left rfl

/-- Staged material validation terminates normally for every expected sequence and window, on both sides of the entry cache length. -/
theorem pending_receive_slots_are_valid_loop_ok
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material) (n : Nat) :
    ∀ (slot : Std.U8) (expected : Std.U64) (left : Std.U8), left.val = n →
      ∃ result, pending_receive_slots_are_valid_loop state pending slot expected left = ok result := by
  induction n with
  | zero =>
    intro slot expected left hleft
    simp [pending_receive_slots_are_valid_loop, loop.eq_def, pending_receive_slots_are_valid_loop.body, show left = 0#u8 by scalar_tac]
  | succ n ih =>
    intro slot expected left hleft
    rw [pending_receive_slots_are_valid_loop, loop.eq_def]
    simp only [pending_receive_slots_are_valid_loop.body, ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, RatchetState.receive_cache_len, bind_tc_ok]
    by_cases hcap : 50 ≤ slot.val
    · simp [hcap]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [array_index_eq_ok state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), array_index_eq_ok pending.staged_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), BeaconcryptCore.core_option_is_some_eq_ok, core.option.Option.as_ref, bind_tc_ok]
      by_cases hlive : UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize state.control.receive_cache.len
      · rw [ite_eq_left hlive]
        by_cases hsome : Std.core.option.Option.is_some (state.receive_slots.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac)) = true
        · exact ⟨false, by simp only [ite_eq_left hsome]⟩
        · rw [ite_eq_right hsome]
          cases hs : pending.staged_slots.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac) with
          | none => exact ⟨false, rfl⟩
          | some staged =>
            simp only [bind_tc_ok]
            obtain ⟨key, hkey⟩ := RatchetState.receive_key_at_total pending.committed_control slot
            obtain ⟨same, hsame⟩ := optional_sequence_eq_ok key (core.option.Option.Some expected)
            obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
            simp only [hkey, hsame, hnext, bind_tc_ok]
            split_ifs with hseq heq hz hmax <;> try exact ⟨_, rfl⟩
            obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
            have hval : expected.val ≠ (core.num.U64.MAX).val := fun hc => hmax (UScalar.eq_of_val_eq hc)
            simp [core.num.U64.MAX, U64.rMax] at hval
            obtain ⟨expected', hexpected, _⟩ := uscalar_add_eq_ok expected 1#u64 (by scalar_tac)
            simpa only [pending_receive_slots_are_valid_loop, pending_receive_slots_are_valid_loop.body, lift, capacity_eq_ok, RatchetState.receive_cache_len, BeaconcryptCore.core_option_is_some_eq_ok, core.option.Option.as_ref, hslot, hexpected, bind_tc_ok] using ih slot' expected' left' (by scalar_tac)
      · rw [ite_eq_right hlive]
        cases hs : pending.staged_slots.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac) with
        | none => exact ⟨false, rfl⟩
        | some staged =>
          simp only [bind_tc_ok]
          obtain ⟨key, hkey⟩ := RatchetState.receive_key_at_total pending.committed_control slot
          obtain ⟨same, hsame⟩ := optional_sequence_eq_ok key (core.option.Option.Some expected)
          obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
          simp only [hkey, hsame, hnext, bind_tc_ok]
          split_ifs with hseq heq hz hmax <;> try exact ⟨_, rfl⟩
          obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
          have hval : expected.val ≠ (core.num.U64.MAX).val := fun hc => hmax (UScalar.eq_of_val_eq hc)
          simp [core.num.U64.MAX, U64.rMax] at hval
          obtain ⟨expected', hexpected, _⟩ := uscalar_add_eq_ok expected 1#u64 (by scalar_tac)
          simpa only [pending_receive_slots_are_valid_loop, pending_receive_slots_are_valid_loop.body, lift, capacity_eq_ok, RatchetState.receive_cache_len, BeaconcryptCore.core_option_is_some_eq_ok, core.option.Option.as_ref, hslot, hexpected, bind_tc_ok] using ih slot' expected' left' (by scalar_tac)

/-- The staged-slot validation wrapper is total on arbitrary typed inputs. -/
theorem pending_receive_slots_are_valid_ok
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material)
    (slot : Std.U8) (expected : Std.U64) (left : Std.U8) :
    ∃ result, pending_receive_slots_are_valid state pending slot expected left = ok result := by
  exact pending_receive_slots_are_valid_loop_ok state pending left.val slot expected left rfl

/-- Checking live slots against their logical sequences terminates normally for every window. -/
theorem refined_receive_slots_match_control_loop_ok
    (state : RefinedRatchet SendChain ReceiveChain Material) (n : Nat) :
    ∀ (slot left : Std.U8), left.val = n →
      ∃ result, refined_receive_slots_match_control_loop state slot left = ok result := by
  induction n with
  | zero =>
    intro slot left hleft
    simp [refined_receive_slots_match_control_loop, loop.eq_def, refined_receive_slots_match_control_loop.body, show left = 0#u8 by scalar_tac]
  | succ n ih =>
    intro slot left hleft
    rw [refined_receive_slots_match_control_loop, loop.eq_def]
    simp only [refined_receive_slots_match_control_loop.body, ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, bind_tc_ok]
    by_cases hcap : 50 ≤ slot.val
    · simp [hcap]
    · rw [ite_eq_right (by scalar_tac)]
      obtain ⟨key, hkey⟩ := RatchetState.receive_key_at_total state.control slot
      simp only [hkey, bind_tc_ok]
      cases key with
      | none => exact ⟨false, rfl⟩
      | some sequence =>
        simp only [array_index_eq_ok state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), core.option.Option.as_ref, bind_tc_ok]
        cases hs : state.receive_slots.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac) with
        | none => exact ⟨false, rfl⟩
        | some cached =>
          by_cases heq : cached.sequence = sequence
          · obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
            obtain ⟨left', hnext, _⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
            simp only [ite_eq_left heq, hslot, hnext, bind_tc_ok]
            simpa only [refined_receive_slots_match_control_loop, refined_receive_slots_match_control_loop.body, lift, capacity_eq_ok, core.option.Option.as_ref, bind_tc_ok] using ih slot' left' (by scalar_tac)
          · exact ⟨false, by simp only [bind_tc_ok, ite_eq_right heq]⟩

/-- Live-slot matching is total on arbitrary typed states. -/
theorem refined_receive_slots_match_control_ok
    (state : RefinedRatchet SendChain ReceiveChain Material) (first_slot remaining : Std.U8) :
    ∃ result, refined_receive_slots_match_control state first_slot remaining = ok result := by
  exact refined_receive_slots_match_control_loop_ok state remaining.val first_slot remaining rfl

/-- Compaction terminates normally while the destination counter cannot overflow, including out-of-range destinations and sources. -/
theorem compact_receive_slots_loop_ok
    (sources : Array Std.U8 50#usize) (n : Nat) :
    ∀ (state : RefinedRatchet SendChain ReceiveChain Material)
      (compacted : Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
      (slot left : Std.U8), left.val = n → slot.val + left.val ≤ 255 →
      ∃ result, compact_receive_slots_loop state sources compacted slot left = ok result := by
  induction n with
  | zero =>
    intro state compacted slot left hleft _
    simp [compact_receive_slots_loop, loop.eq_def, compact_receive_slots_loop.body, show left = 0#u8 by scalar_tac]
  | succ n ih =>
    intro state compacted slot left hleft hbound
    obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨left', hnext, _⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
    have hstep : (∃ y, compact_receive_slots_loop.body sources state compacted slot left = ok (.done y)) ∨
        ∃ x', compact_receive_slots_loop.body sources state compacted slot left = ok (.cont x') ∧
          ∃ r, compact_receive_slots_loop x'.1 sources x'.2.1 x'.2.2.1 x'.2.2.2 = ok r := by
      simp only [compact_receive_slots_loop.body, ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, hslot, hnext, bind_tc_ok]
      by_cases hdest : UScalar.cast UScalarTy.Usize slot < UScalar.cast UScalarTy.Usize 50#u64
      · rw [ite_eq_left hdest]
        simp only [array_index_eq_ok sources (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), bind_tc_ok]
        by_cases hsrc : UScalar.cast UScalarTy.Usize (sources.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac)) < UScalar.cast UScalarTy.Usize 50#u64
        · rw [ite_eq_left hsrc]
          simp! only [array_index_mut_eq_ok state.receive_slots _ (by scalar_tac : (UScalar.cast UScalarTy.Usize (sources.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac))).val < state.receive_slots.length), core.option.Option.take, Std.core.option.Option.take, bind_tc_ok]
          simp! only [massert, ite_eq_left (show UScalar.cast UScalarTy.Usize slot < 50#usize by scalar_tac), array_index_mut_eq_ok compacted (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), bind_tc_ok]
          rw [array_update_eq_ok _ _ _ (by scalar_tac)]
          simp only [bind_tc_ok]
          exact Or.inr ⟨_, rfl, ih _ _ slot' left' (by scalar_tac) (by scalar_tac)⟩
        · rw [ite_eq_right hsrc]
          exact Or.inr ⟨_, rfl, ih state compacted slot' left' (by scalar_tac) (by scalar_tac)⟩
      · rw [ite_eq_right hdest]
        exact Or.inr ⟨_, rfl, ih state compacted slot' left' (by scalar_tac) (by scalar_tac)⟩
    exact BeaconcryptCore.PanicFreedom.loop_step_ok _ _ hstep

/-- Compaction returns normally for arbitrary source maps and survivor counts. -/
theorem compact_receive_slots_ok
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (sources : Array Std.U8 50#usize) (kept : Std.U8) :
    ∃ result, compact_receive_slots state sources kept = ok result := by
  obtain ⟨compacted, hcompacted⟩ : ∃ compacted, empty_material_slots Material = ok compacted := ⟨_, rfl⟩
  obtain ⟨⟨compactedState, compactedSlots⟩, hresult⟩ := compact_receive_slots_loop_ok sources kept.val state compacted 0#u8 kept rfl (by scalar_tac)
  simp only [compact_receive_slots, hcompacted, hresult, bind_tc_ok]
  exact ⟨_, rfl⟩

end beaconcrypt_core.ratchet.refined

namespace beaconcrypt_core.ratchet.control

/-- Counting older cached keys terminates normally whenever the running count does not exceed the slot index. -/
theorem count_older_receive_keys_loop_ok
    (a : Array Std.U64 50#usize) (sequence : Std.U64) (n : Nat) :
    ∀ (slot remaining older : Std.U8), remaining.val = n → older.val ≤ slot.val →
      ∃ result, count_older_receive_keys_loop a sequence slot remaining older = ok result := by
  induction n with
  | zero =>
    intro slot remaining older hremaining _
    simp [count_older_receive_keys_loop, loop.eq_def, count_older_receive_keys_loop.body, show remaining = 0#u8 by scalar_tac]
  | succ n ih =>
    intro slot remaining older hremaining holder
    rw [count_older_receive_keys_loop, loop.eq_def]
    simp only [count_older_receive_keys_loop.body, ite_eq_left (by scalar_tac : remaining > 0#u8), lift, capacity_eq_ok, bind_tc_ok]
    by_cases hcap : 50 ≤ slot.val
    · simp [hcap]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [array_index_eq_ok a (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), bind_tc_ok]
      obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
      obtain ⟨remaining', hnext, _⟩ := uscalar_sub_eq_ok remaining 1#u8 (by scalar_tac)
      by_cases hlt : a.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac) < sequence
      · obtain ⟨older', holder', _⟩ := uscalar_add_eq_ok older 1#u8 (by scalar_tac)
        simp only [ite_eq_left hlt, holder', hslot, hnext, bind_tc_ok]
        simpa only [count_older_receive_keys_loop, count_older_receive_keys_loop.body, lift, capacity_eq_ok, bind_tc_ok] using ih slot' remaining' older' (by scalar_tac) (by scalar_tac)
      · simp only [ite_eq_right hlt, hslot, hnext, bind_tc_ok]
        simpa only [count_older_receive_keys_loop, count_older_receive_keys_loop.body, lift, capacity_eq_ok, bind_tc_ok] using ih slot' remaining' older (by scalar_tac) (by scalar_tac)

/-- Counting older cached keys is total on arbitrary typed states, including an excessive cache length. -/
theorem count_older_receive_keys_ok (state : RatchetState) (sequence : Std.U64) :
    ∃ result, count_older_receive_keys state sequence = ok result := by
  exact count_older_receive_keys_loop_ok state.receive_cache.entries sequence state.receive_cache.len.val 0#u8 state.receive_cache.len 0#u8 rfl (le_refl _)

/-- Retaining the newer cached keys terminates normally for every window, returning no eviction when a slot or survivor index leaves the cache. -/
theorem retain_newer_receive_keys_loop_ok
    (send receive : Std.U64) (a : Array Std.U64 50#usize) (remaining count : Std.U8) (n : Nat) :
    ∀ (entries : Array Std.U64 50#usize) (sources : Array Std.U8 50#usize) (kept slot left : Std.U8),
      left.val = n →
      ∃ result, retain_newer_receive_keys_loop send receive a remaining count entries sources kept slot left = ok result := by
  induction n with
  | zero =>
    intro entries sources kept slot left hleft
    simp [retain_newer_receive_keys_loop, loop.eq_def, retain_newer_receive_keys_loop.body, show left = 0#u8 by scalar_tac]
  | succ n ih =>
    intro entries sources kept slot left hleft
    have hstep : (∃ y, retain_newer_receive_keys_loop.body send receive a remaining count entries sources kept slot left = ok (.done y)) ∨
        ∃ x', retain_newer_receive_keys_loop.body send receive a remaining count entries sources kept slot left = ok (.cont x') ∧
          ∃ r, retain_newer_receive_keys_loop send receive a remaining count x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.1 x'.2.2.2.2 = ok r := by
      simp only [retain_newer_receive_keys_loop.body, ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, bind_tc_ok]
      by_cases hcap : UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize 50#u64
      · rw [ite_eq_left hcap]
        exact Or.inl ⟨_, rfl⟩
      · rw [ite_eq_right hcap]
        by_cases hkept : UScalar.cast UScalarTy.Usize kept ≥ UScalar.cast UScalarTy.Usize 50#u64
        · rw [ite_eq_left hkept]
          exact Or.inl ⟨_, rfl⟩
        · rw [ite_eq_right hkept]
          simp only [array_index_eq_ok a (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), bind_tc_ok]
          obtain ⟨older, holder⟩ := count_older_receive_keys_ok { send_sequence := send, receive_sequence := receive, receive_cache := { entries := a, len := remaining } } (a.val[(UScalar.cast UScalarTy.Usize slot).val]'(by scalar_tac))
          obtain ⟨slot', hslot, _⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
          obtain ⟨left', hnext, _⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
          simp only [holder, hslot, hnext, bind_tc_ok]
          by_cases hkeep : older ≥ count
          · obtain ⟨kept', hkept', _⟩ := uscalar_add_eq_ok kept 1#u8 (by scalar_tac)
            simp only [ite_eq_left hkeep, array_update_eq_ok entries (UScalar.cast UScalarTy.Usize kept) _ (by scalar_tac), array_update_eq_ok sources (UScalar.cast UScalarTy.Usize kept) _ (by scalar_tac), hkept', bind_tc_ok]
            exact Or.inr ⟨_, rfl, ih _ _ kept' slot' left' (by scalar_tac)⟩
          · simp only [ite_eq_right hkeep, bind_tc_ok]
            exact Or.inr ⟨_, rfl, ih entries sources kept slot' left' (by scalar_tac)⟩
    exact BeaconcryptCore.PanicFreedom.loop_step_ok _ _ hstep

/-- Retaining the newer cached keys is total on arbitrary typed states and counts. -/
theorem retain_newer_receive_keys_ok (state : RatchetState) (count : Std.U8) :
    ∃ result, retain_newer_receive_keys state count = ok result := by
  unfold retain_newer_receive_keys
  exact retain_newer_receive_keys_loop_ok state.send_sequence state.receive_sequence state.receive_cache.entries state.receive_cache.len count state.receive_cache.len.val _ _ 0#u8 0#u8 state.receive_cache.len rfl

/-- Oldest-key eviction returns normally on arbitrary typed states, rejecting malformed caches and counts as an absent eviction. -/
theorem evict_oldest_receive_keys_ok (state : RatchetState) (count : Std.U8) :
    ∃ result, evict_oldest_receive_keys state count = ok result := by
  simp only [evict_oldest_receive_keys, lift, capacity_eq_ok, bind_tc_ok]
  by_cases hlen : UScalar.cast UScalarTy.Usize state.receive_cache.len > UScalar.cast UScalarTy.Usize 50#u64
  · simp only [ite_eq_left hlen, RustM.ok.injEq, exists_eq']
  · rw [ite_eq_right hlen]
    by_cases hcount : count > state.receive_cache.len
    · simp only [ite_eq_left hcount, RustM.ok.injEq, exists_eq']
    · rw [ite_eq_right hcount]
      obtain ⟨o, ho⟩ := retain_newer_receive_keys_ok state count
      simp only [ho, bind_tc_ok]
      cases o with
      | none => exact ⟨_, rfl⟩
      | some eviction =>
        obtain ⟨kept, hkept, _⟩ := uscalar_sub_eq_ok state.receive_cache.len count (by scalar_tac)
        simp only [hkept, bind_tc_ok]
        split_ifs <;> exact ⟨_, rfl⟩

end beaconcrypt_core.ratchet.control

/-- info: 'beaconcrypt_core.ratchet.refined.refined_receive_slots_are_empty_loop_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beaconcrypt_core.ratchet.refined.refined_receive_slots_are_empty_loop_ok

/-- info: 'beaconcrypt_core.ratchet.refined.pending_receive_slots_are_valid_loop_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beaconcrypt_core.ratchet.refined.pending_receive_slots_are_valid_loop_ok

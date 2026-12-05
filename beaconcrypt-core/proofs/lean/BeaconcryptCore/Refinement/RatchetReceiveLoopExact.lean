import BeaconcryptCore.PanicFreedom.RatchetReceive

/-!
# Exact material receive loop behavior

The lemmas in this file describe the validated array windows and the exact copy-and-clear behavior of future material publication. They reason about the extracted loops without changing the ideal ratchet model.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core.ratchet.control

set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace beaconcrypt_core.ratchet.refined

variable {SendChain ReceiveChain Material : Type}

private theorem array_index_bang {α : Type} [Inhabited α] {n : Std.Usize}
    (v : Std.Array α n) (i : Std.Usize) (h : i.val < v.length) :
    v.index_usize i = ok v.val[i.val]! := by
  simpa only [getElem!_pos v.val i.val (by simpa using h)] using array_index_eq_ok v i h

private theorem array_set_bang {α : Type} [Inhabited α] {n : Std.Usize}
    (v : Std.Array α n) (i : Std.Usize) (x : α) (j : Nat) (h : j < v.length) :
    (v.set i x).val[j]! = if i.val = j then x else v.val[j]! := by
  by_cases heq : i.val = j
  · simpa only [ite_eq_left heq, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq v i j x ⟨heq, h⟩
  · simpa only [ite_eq_right heq, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_ne v i j x heq

/-- Publication copies precisely its bounded window and clears precisely the same staged slots. -/
theorem publish_future_receive_slots_loop_exact (n : Nat) :
    ∀ (state : RefinedRatchet SendChain ReceiveChain Material)
      (staged : Std.Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
      (slot left : Std.U8), left.val = n → slot.val + left.val ≤ 50 →
      ∃ out remaining, publish_future_receive_slots_loop state staged slot left = ok (out, remaining) ∧
        out.control = state.control ∧ out.send_chain = state.send_chain ∧
        out.receive_chain = state.receive_chain ∧
        (∀ i, i < 50 → out.receive_slots.val[i]! =
          if slot.val ≤ i ∧ i < slot.val + left.val then staged.val[i]! else state.receive_slots.val[i]!) ∧
        (∀ i, i < 50 → remaining.val[i]! =
          if slot.val ≤ i ∧ i < slot.val + left.val then core.option.Option.None else staged.val[i]!) := by
  induction n with
  | zero =>
    intro state staged slot left hleft hbound
    have hz : left = 0#u8 := by scalar_tac
    simp [hz, publish_future_receive_slots_loop, loop.eq_def,
      publish_future_receive_slots_loop.body]
  | succ n ih =>
    intro state staged slot left hleft hbound
    rw [publish_future_receive_slots_loop, loop.eq_def]
    simp only [publish_future_receive_slots_loop.body,
      ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_right (by scalar_tac : ¬ UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize 50#u64)]
    simp only [Array.index_mut_usize,
      array_index_bang staged (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
      array_index_bang state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
      bind_tc_ok, core.option.Option.take, Std.core.option.Option.take, massert,
      ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize slot < 50#usize)]
    dsimp! only
    rw [Array.set_getElem!_eq, array_update_eq_ok _ _ _ (by scalar_tac)]
    obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
    obtain ⟨out, remaining, hrun, hcontrol, hsend, hreceive, hslots, hremaining⟩ :=
      ih { state with receive_slots := (state.receive_slots.set (UScalar.cast UScalarTy.Usize slot)
          staged.val[(UScalar.cast UScalarTy.Usize slot).val]!) }
        (staged.set (UScalar.cast UScalarTy.Usize slot) core.option.Option.None)
        slot' left' (by scalar_tac) (by scalar_tac)
    simp! only [publish_future_receive_slots_loop, publish_future_receive_slots_loop.body,
      lift, capacity_eq_ok, bind_tc_ok, Array.index_mut_usize, core.option.Option.take,
      Std.core.option.Option.take, massert] at hrun
    refine ⟨out, remaining, by simpa only [hslot, hnext, bind_tc_ok] using hrun,
      hcontrol, hsend, hreceive, ?_, ?_⟩
    · intro i hi
      rw [hslots i hi, array_set_bang staged _ _ i (by scalar_tac),
        array_set_bang state.receive_slots _ _ i (by scalar_tac)]
      have hcast : (UScalar.cast UScalarTy.Usize slot).val = slot.val := by simp_scalar
      simp only [hcast]
      split_ifs <;> first | rfl | scalar_tac
    · intro i hi
      rw [hremaining i hi, array_set_bang staged _ _ i (by scalar_tac)]
      split_ifs <;> first | rfl | scalar_tac

/-- The public publication helper has the same exact copy-and-clear semantics. -/
theorem publish_future_receive_slots_exact
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (staged : Std.Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
    (slot left : Std.U8) (hbound : slot.val + left.val ≤ 50) :
    ∃ out remaining, publish_future_receive_slots state staged slot left = ok (out, remaining) ∧
      out.control = state.control ∧ out.send_chain = state.send_chain ∧
      out.receive_chain = state.receive_chain ∧
      (∀ i, i < 50 → out.receive_slots.val[i]! =
        if slot.val ≤ i ∧ i < slot.val + left.val then staged.val[i]! else state.receive_slots.val[i]!) ∧
      (∀ i, i < 50 → remaining.val[i]! =
        if slot.val ≤ i ∧ i < slot.val + left.val then core.option.Option.None else staged.val[i]!) :=
  publish_future_receive_slots_loop_exact left.val state staged slot left rfl hbound

private theorem receive_key_at_exact (state : ratchet.control.RatchetState) (slot : Std.U8)
    (hlen : slot.val < state.receive_cache.len.val) (hcap : slot.val < 50) :
    ratchet.control.RatchetState.receive_key_at state slot =
      ok (core.option.Option.Some state.receive_cache.entries.val[slot.val]!) := by
  simp only [ratchet.control.RatchetState.receive_key_at, SequenceCache.entry, lift, capacity_eq_ok,
    bind_tc_ok, ite_eq_left (by scalar_tac : slot < state.receive_cache.len),
    ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize slot < UScalar.cast UScalarTy.Usize 50#u64),
    entries_index_eq_ok _ _ hcap]

/-- One unfolding of the generic Rust loop combinator. -/
private theorem std_loop_unfold {α β : Type} (body : α → RustM (ControlFlow α β)) (x : α) :
    Std.loop body x = (body x >>= fun r =>
      match r with
      | ControlFlow.cont y => Std.loop body y
      | ControlFlow.done v => ok v) := by
  conv_lhs => rw [Std.loop]
  cases body x <;> rfl

/-- One unfolding of the staged-slot validation loop, keeping the recursive call folded. -/
private theorem pending_receive_slots_are_valid_loop_unfold
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material) (slot : Std.U8) (expected : Std.U64)
    (left : Std.U8) :
    pending_receive_slots_are_valid_loop state pending slot expected left =
      (pending_receive_slots_are_valid_loop.body state pending slot expected left >>= fun r =>
        match r with
        | ControlFlow.cont x => pending_receive_slots_are_valid_loop state pending x.1 x.2.1 x.2.2
        | ControlFlow.done v => ok v) := by
  rw [pending_receive_slots_are_valid_loop, std_loop_unfold]
  show (pending_receive_slots_are_valid_loop.body state pending slot expected left >>= _) = _
  congr 1
  funext r
  rcases r with x | v
  · rfl
  · rfl

/-- Exact staged sequence matches make validation succeed when every destination at or beyond the entry cache length is empty; destinations below the entry cache length are vacated by eviction at publication and are not inspected. -/
theorem pending_receive_slots_are_valid_loop_true
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material) (n : Nat) :
    ∀ (slot : Std.U8) (expected : Std.U64) (left : Std.U8), left.val = n →
      slot.val + left.val ≤ 50 →
      slot.val + left.val ≤ pending.committed_control.receive_cache.len.val →
      expected.val + left.val ≤ 2 ^ 64 →
      (∀ i, slot.val ≤ i → i < slot.val + left.val → state.control.receive_cache.len.val ≤ i →
        state.receive_slots.val[i]! = core.option.Option.None) →
      (∀ j, j < left.val → ∃ cached,
        pending.staged_slots.val[slot.val + j]! = core.option.Option.Some cached ∧
        cached.sequence.val = expected.val + j ∧
        pending.committed_control.receive_cache.entries.val[slot.val + j]! = cached.sequence) →
      pending_receive_slots_are_valid_loop state pending slot expected left = ok true := by
  induction n with
  | zero =>
    intro slot expected left hleft hcap hlen hseq hempty hstaged
    simp only [pending_receive_slots_are_valid_loop, loop.eq_def,
      pending_receive_slots_are_valid_loop.body, ite_eq_right (by scalar_tac : ¬left > 0#u8)]
  | succ n ih =>
    intro slot expected left hleft hcap hlen hseq hempty hstaged
    obtain ⟨cached, hcached, hcachedseq, hkey⟩ := hstaged 0 (by omega)
    have heq : cached.sequence = expected := by scalar_tac
    simp only [Nat.add_zero] at hcached hcachedseq hkey
    have hcast : (UScalar.cast UScalarTy.Usize slot).val = slot.val := by simp_scalar
    rw [pending_receive_slots_are_valid_loop_unfold]
    simp only [pending_receive_slots_are_valid_loop.body,
      ite_eq_left (by scalar_tac : left > 0#u8), lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_right (by scalar_tac : ¬ UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize 50#u64),
      RatchetState.receive_cache_len]
    by_cases hbelow : UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize state.control.receive_cache.len
    · have hnone := hempty slot.val (by omega) (by omega) (by scalar_tac)
      simp only [ite_eq_left hbelow,
        array_index_bang state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
        array_index_bang pending.staged_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
        hcast, hnone, BeaconcryptCore.core_option_is_some_eq_ok, Std.core.option.Option.is_some,
        hcached, core.option.Option.as_ref]
      simp only [Option.isSome, core.option.Option.None, Bool.false_eq_true, ite_false, heq, ite_true,
        receive_key_at_exact pending.committed_control slot (by omega) (by omega), hkey,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
        bind_tc_ok, beq_self_eq_true]
      obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
      by_cases hz : left' = 0#u8
      · simp only [hnext, bind_tc_ok, hz, ite_true]
      · have hmax : expected ≠ core.num.U64.MAX := by
          simp only [core.num.U64.MAX, U64.rMax]; scalar_tac
        obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
        obtain ⟨expected', hexpected, hexpectedval⟩ := uscalar_add_eq_ok expected 1#u64 (by scalar_tac)
        have hrun := ih slot' expected' left' (by scalar_tac) (by scalar_tac) (by scalar_tac)
          (by scalar_tac) (fun i hi hj hl => hempty i (by scalar_tac) (by scalar_tac) hl) (by
            intro j hj
            obtain ⟨next, hnextcached, hnextseq, hnextkey⟩ := hstaged (j + 1) (by scalar_tac)
            exact ⟨next, by convert hnextcached using 2; scalar_tac,
              by scalar_tac, by convert hnextkey using 2; scalar_tac⟩)
        simp only [hnext, hslot, hexpected, bind_tc_ok, ite_eq_right hz, ite_eq_right hmax]
        exact hrun
    · simp only [ite_eq_right hbelow,
        array_index_bang pending.staged_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
        hcast, hcached, core.option.Option.as_ref]
      simp only [heq, ite_true,
        receive_key_at_exact pending.committed_control slot (by omega) (by omega), hkey,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
        bind_tc_ok, beq_self_eq_true]
      obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
      by_cases hz : left' = 0#u8
      · simp only [hnext, bind_tc_ok, hz, ite_true]
      · have hmax : expected ≠ core.num.U64.MAX := by
          simp only [core.num.U64.MAX, U64.rMax]; scalar_tac
        obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
        obtain ⟨expected', hexpected, hexpectedval⟩ := uscalar_add_eq_ok expected 1#u64 (by scalar_tac)
        have hrun := ih slot' expected' left' (by scalar_tac) (by scalar_tac) (by scalar_tac)
          (by scalar_tac) (fun i hi hj hl => hempty i (by scalar_tac) (by scalar_tac) hl) (by
            intro j hj
            obtain ⟨next, hnextcached, hnextseq, hnextkey⟩ := hstaged (j + 1) (by scalar_tac)
            exact ⟨next, by convert hnextcached using 2; scalar_tac,
              by scalar_tac, by convert hnextkey using 2; scalar_tac⟩)
        simp only [hnext, hslot, hexpected, bind_tc_ok, ite_eq_right hz, ite_eq_right hmax]
        exact hrun

/-- Staged validation accepts a bounded consecutive sequence window whose destinations at or beyond the entry cache length are empty. -/
theorem pending_receive_slots_are_valid_true
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material)
    (slot : Std.U8) (expected : Std.U64) (left : Std.U8)
    (hcap : slot.val + left.val ≤ 50)
    (hlen : slot.val + left.val ≤ pending.committed_control.receive_cache.len.val)
    (hseq : expected.val + left.val ≤ 2 ^ 64)
    (hempty : ∀ i, slot.val ≤ i → i < slot.val + left.val → state.control.receive_cache.len.val ≤ i →
      state.receive_slots.val[i]! = core.option.Option.None)
    (hstaged : ∀ j, j < left.val → ∃ cached,
      pending.staged_slots.val[slot.val + j]! = core.option.Option.Some cached ∧
      cached.sequence.val = expected.val + j ∧
      pending.committed_control.receive_cache.entries.val[slot.val + j]! = cached.sequence) :
    pending_receive_slots_are_valid state pending slot expected left = ok true :=
  pending_receive_slots_are_valid_loop_true state pending left.val slot expected left rfl
    hcap hlen hseq hempty hstaged

/-- One unfolding of the slot-control agreement loop, keeping the recursive call folded. -/
private theorem refined_receive_slots_match_control_loop_unfold
    (state : RefinedRatchet SendChain ReceiveChain Material) (slot left : Std.U8) :
    refined_receive_slots_match_control_loop state slot left =
      (refined_receive_slots_match_control_loop.body state slot left >>= fun r =>
        match r with
        | ControlFlow.cont x => refined_receive_slots_match_control_loop state x.1 x.2
        | ControlFlow.done v => ok v) := by
  rw [refined_receive_slots_match_control_loop, std_loop_unfold]
  show (refined_receive_slots_match_control_loop.body state slot left >>= _) = _
  congr 1
  funext r
  rcases r with x | v
  · rfl
  · rfl

/-- Every live material slot in a bounded window that holds a key tagged with the sequence number of the same control slot passes the slot-control agreement check. -/
theorem refined_receive_slots_match_control_loop_true
    (state : RefinedRatchet SendChain ReceiveChain Material) (n : Nat) :
    ∀ (slot left : Std.U8), left.val = n → slot.val + left.val ≤ 50 →
      slot.val + left.val ≤ state.control.receive_cache.len.val →
      (∀ i, slot.val ≤ i → i < slot.val + left.val → ∃ cached : CachedReceiveKey Material,
        state.receive_slots.val[i]! = core.option.Option.Some cached ∧
        cached.sequence = state.control.receive_cache.entries.val[i]!) →
      refined_receive_slots_match_control_loop state slot left = ok true := by
  induction n with
  | zero =>
    intro slot left hleft hcap hlen hmatch
    simp only [refined_receive_slots_match_control_loop, loop.eq_def,
      refined_receive_slots_match_control_loop.body, ite_eq_right (by scalar_tac : ¬left > 0#u8)]
  | succ n ih =>
    intro slot left hleft hcap hlen hmatch
    obtain ⟨cached, hcached, hseq⟩ := hmatch slot.val (by omega) (by omega)
    have hcast : (UScalar.cast UScalarTy.Usize slot).val = slot.val := by simp_scalar
    rw [refined_receive_slots_match_control_loop_unfold]
    simp only [refined_receive_slots_match_control_loop.body, ite_eq_left (by scalar_tac : left > 0#u8),
      lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize 50#u64),
      receive_key_at_exact state.control slot (by omega) (by omega),
      array_index_bang state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
      hcast, hcached, core.option.Option.as_ref, hseq, ite_true]
    obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
    have hrun := ih slot' left' (by scalar_tac) (by scalar_tac) (by scalar_tac)
      (fun i hi hj => hmatch i (by scalar_tac) (by scalar_tac))
    simp only [hslot, hnext, bind_tc_ok]
    exact hrun

/-- The public slot-control agreement check accepts a bounded window of live slots that hold keys tagged with their control sequence numbers. -/
theorem refined_receive_slots_match_control_true
    (state : RefinedRatchet SendChain ReceiveChain Material) (slot left : Std.U8)
    (hcap : slot.val + left.val ≤ 50)
    (hlen : slot.val + left.val ≤ state.control.receive_cache.len.val)
    (hmatch : ∀ i, slot.val ≤ i → i < slot.val + left.val → ∃ cached : CachedReceiveKey Material,
      state.receive_slots.val[i]! = core.option.Option.Some cached ∧
      cached.sequence = state.control.receive_cache.entries.val[i]!) :
    refined_receive_slots_match_control state slot left = ok true :=
  refined_receive_slots_match_control_loop_true state left.val slot left rfl hcap hlen hmatch

/-- A bounded empty material window passes destination validation. -/
theorem refined_receive_slots_are_empty_loop_true
    (state : RefinedRatchet SendChain ReceiveChain Material) (n : Nat) :
    ∀ (slot left : Std.U8), left.val = n → slot.val + left.val ≤ 50 →
      (∀ i, slot.val ≤ i → i < slot.val + left.val →
        state.receive_slots.val[i]! = core.option.Option.None) →
      refined_receive_slots_are_empty_loop state slot left = ok true := by
  induction n with
  | zero =>
    intro slot left hleft hcap hempty
    simp only [refined_receive_slots_are_empty_loop, loop.eq_def,
      refined_receive_slots_are_empty_loop.body, ite_eq_right (by scalar_tac : ¬left > 0#u8)]
  | succ n ih =>
    intro slot left hleft hcap hempty
    rw [refined_receive_slots_are_empty_loop, loop.eq_def]
    simp only [refined_receive_slots_are_empty_loop.body, ite_eq_left (by scalar_tac : left > 0#u8),
      lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize 50#u64),
      array_index_bang state.receive_slots (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
      show (UScalar.cast UScalarTy.Usize slot).val = slot.val by simp_scalar,
      hempty slot.val (by omega) (by omega), BeaconcryptCore.core_option_is_some_eq_ok,
      Std.core.option.Option.is_some, Option.isSome, core.option.Option.None, Bool.false_eq_true, ite_false]
    obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
    have hrun := ih slot' left' (by scalar_tac) (by scalar_tac)
      (fun i hi hj => hempty i (by scalar_tac) (by scalar_tac))
    simp only [refined_receive_slots_are_empty_loop, refined_receive_slots_are_empty_loop.body,
      lift, capacity_eq_ok, BeaconcryptCore.core_option_is_some_eq_ok, Std.core.option.Option.is_some, Option.isSome,
      bind_tc_ok] at hrun
    simpa only [hslot, hnext, bind_tc_ok] using hrun

/-- The public destination validator accepts bounded empty windows. -/
theorem refined_receive_slots_are_empty_true
    (state : RefinedRatchet SendChain ReceiveChain Material) (slot left : Std.U8)
    (hcap : slot.val + left.val ≤ 50)
    (hempty : ∀ i, slot.val ≤ i → i < slot.val + left.val →
      state.receive_slots.val[i]! = core.option.Option.None) :
    refined_receive_slots_are_empty state slot left = ok true :=
  refined_receive_slots_are_empty_loop_true state left.val slot left rfl hcap hempty

/-- Equal bounded logical cache windows pass prefix validation. -/
theorem receive_control_prefix_matches_loop_true
    (entry committed : ratchet.control.RatchetState) (n : Nat) :
    ∀ (slot left : Std.U8), left.val = n → slot.val + left.val ≤ 50 →
      slot.val + left.val ≤ entry.receive_cache.len.val →
      slot.val + left.val ≤ committed.receive_cache.len.val →
      (∀ i, slot.val ≤ i → i < slot.val + left.val →
        entry.receive_cache.entries.val[i]! = committed.receive_cache.entries.val[i]!) →
      receive_control_prefix_matches_loop entry committed slot left = ok true := by
  induction n with
  | zero =>
    intro slot left hleft hcap hentry hcommitted hmatch
    simp only [receive_control_prefix_matches_loop, loop.eq_def,
      receive_control_prefix_matches_loop.body, ite_eq_right (by scalar_tac : ¬left > 0#u8)]
  | succ n ih =>
    intro slot left hleft hcap hentry hcommitted hmatch
    rw [receive_control_prefix_matches_loop, loop.eq_def]
    simp only [receive_control_prefix_matches_loop.body, ite_eq_left (by scalar_tac : left > 0#u8),
      lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize slot ≥ UScalar.cast UScalarTy.Usize 50#u64),
      receive_key_at_exact entry slot (by omega) (by omega),
      receive_key_at_exact committed slot (by omega) (by omega),
      hmatch slot.val (by omega) (by omega), core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.U64.Insts.CoreCmpPartialEqU64, beq_self_eq_true, ite_true]
    obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
    have hrun := ih slot' left' (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
      (fun i hi hj => hmatch i (by scalar_tac) (by scalar_tac))
    simp only [receive_control_prefix_matches_loop, receive_control_prefix_matches_loop.body,
      lift, capacity_eq_ok, bind_tc_ok, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.U64.Insts.CoreCmpPartialEqU64] at hrun
    simpa only [hslot, hnext, bind_tc_ok] using hrun

/-- The public prefix validator accepts equal bounded logical cache windows. -/
theorem receive_control_prefix_matches_true
    (entry committed : ratchet.control.RatchetState) (slot left : Std.U8)
    (hcap : slot.val + left.val ≤ 50)
    (hentry : slot.val + left.val ≤ entry.receive_cache.len.val)
    (hcommitted : slot.val + left.val ≤ committed.receive_cache.len.val)
    (hmatch : ∀ i, slot.val ≤ i → i < slot.val + left.val →
      entry.receive_cache.entries.val[i]! = committed.receive_cache.entries.val[i]!) :
    receive_control_prefix_matches entry committed slot left = ok true :=
  receive_control_prefix_matches_loop_true entry committed left.val slot left rfl
    hcap hentry hcommitted hmatch

/-- One unfolding of the slot compaction loop, keeping the recursive call folded. -/
private theorem compact_receive_slots_loop_unfold
    (state : RefinedRatchet SendChain ReceiveChain Material) (sources : Std.Array Std.U8 50#usize)
    (compacted : Std.Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
    (slot left : Std.U8) :
    compact_receive_slots_loop state sources compacted slot left =
      (compact_receive_slots_loop.body sources state compacted slot left >>= fun r =>
        match r with
        | ControlFlow.cont x => compact_receive_slots_loop x.1 sources x.2.1 x.2.2.1 x.2.2.2
        | ControlFlow.done v => ok v) := by
  rw [compact_receive_slots_loop, std_loop_unfold]
  show (compact_receive_slots_loop.body sources state compacted slot left >>= _) = _
  congr 1
  funext r
  rcases r with x | v
  · rfl
  · rfl

/-- The compaction loop moves, for every destination slot of its window, the live material of its source slot into the compacted array, provided the sources of the window are in range and pairwise distinct; it leaves every other compacted slot and the counters and chains unchanged. -/
theorem compact_receive_slots_loop_exact (sources : Std.Array Std.U8 50#usize) (n : Nat) :
    ∀ (state : RefinedRatchet SendChain ReceiveChain Material)
      (compacted : Std.Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
      (slot left : Std.U8), left.val = n → slot.val + left.val ≤ 50 →
      (∀ k, slot.val ≤ k → k < slot.val + left.val → (sources.val[k]!).val < 50) →
      (∀ k k', slot.val ≤ k → k < slot.val + left.val → slot.val ≤ k' → k' < slot.val + left.val →
        (sources.val[k]!).val = (sources.val[k']!).val → k = k') →
      ∃ out result, compact_receive_slots_loop state sources compacted slot left = ok (out, result) ∧
        out.control = state.control ∧ out.send_chain = state.send_chain ∧
        out.receive_chain = state.receive_chain ∧
        ∀ d, d < 50 → result.val[d]! =
          if slot.val ≤ d ∧ d < slot.val + left.val
          then state.receive_slots.val[(sources.val[d]!).val]! else compacted.val[d]! := by
  induction n with
  | zero =>
    intro state compacted slot left hleft hbound hsrc hinj
    have hz : left = 0#u8 := by scalar_tac
    refine ⟨state, compacted, ?_, rfl, rfl, rfl, fun d _ => by rw [ite_eq_right (by omega)]⟩
    rw [compact_receive_slots_loop_unfold]
    simp [compact_receive_slots_loop.body, hz]
  | succ n ih =>
    intro state compacted slot left hleft hbound hsrc hinj
    have hcast : (UScalar.cast UScalarTy.Usize slot).val = slot.val := by simp_scalar
    have hsrc0 := hsrc slot.val (by omega) (by omega)
    have hscast : (UScalar.cast UScalarTy.Usize sources.val[slot.val]!).val = (sources.val[slot.val]!).val := by
      simp_scalar
    obtain ⟨slot', hslot, hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨left', hnext, hnextval⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
    obtain ⟨out, result, hrun, hcontrol, hsend, hreceive, hresult⟩ :=
      ih { state with receive_slots := state.receive_slots.set (UScalar.cast UScalarTy.Usize sources.val[slot.val]!) core.option.Option.None }
        (compacted.set (UScalar.cast UScalarTy.Usize slot)
          state.receive_slots.val[(sources.val[slot.val]!).val]!)
        slot' left' (by scalar_tac) (by scalar_tac)
        (fun k hk1 hk2 => hsrc k (by scalar_tac) (by scalar_tac))
        (fun k k' hk1 hk2 hk1' hk2' => hinj k k' (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac))
    refine ⟨out, result, ?_, hcontrol, hsend, hreceive, ?_⟩
    · rw [compact_receive_slots_loop_unfold]
      simp only [compact_receive_slots_loop.body, ite_eq_left (by scalar_tac : left > 0#u8), lift,
        capacity_eq_ok, bind_tc_ok,
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize slot < UScalar.cast UScalarTy.Usize 50#u64),
        array_index_bang sources (UScalar.cast UScalarTy.Usize slot) (by scalar_tac), hcast,
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize sources.val[slot.val]! < UScalar.cast UScalarTy.Usize 50#u64),
        Array.index_mut_usize,
        array_index_bang state.receive_slots (UScalar.cast UScalarTy.Usize sources.val[slot.val]!) (by scalar_tac),
        array_index_bang compacted (UScalar.cast UScalarTy.Usize slot) (by scalar_tac),
        core.option.Option.take, Std.core.option.Option.take, massert,
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize slot < 50#usize), hscast]
      dsimp! only
      have hsetid : compacted.set (UScalar.cast UScalarTy.Usize slot) compacted.val[slot.val]! = compacted := by
        have h := Array.set_getElem!_eq compacted (UScalar.cast UScalarTy.Usize slot)
        rw [hcast] at h
        exact h
      rw [hsetid, array_update_eq_ok _ _ _ (by scalar_tac)]
      simp only [bind_tc_ok, hslot, hnext]
      exact hrun
    · intro d hd
      rw [hresult d hd]
      by_cases hds : d = slot.val
      · subst hds
        rw [ite_eq_right (by scalar_tac), array_set_bang compacted _ _ _ (by scalar_tac), hcast,
          ite_eq_left rfl, ite_eq_left (by omega)]
      · by_cases hwin : slot'.val ≤ d ∧ d < slot'.val + left'.val
        · rw [ite_eq_left hwin, ite_eq_left (by scalar_tac)]
          dsimp only
          rw [array_set_bang state.receive_slots _ _ _ (by have := hsrc d (by scalar_tac) (by scalar_tac); scalar_tac), hscast]
          rw [ite_eq_right]
          intro heq
          exact hds (hinj d slot.val (by scalar_tac) (by scalar_tac) (by omega) (by omega) heq.symm)
        · rw [ite_eq_right hwin, ite_eq_right (by scalar_tac),
            array_set_bang compacted _ _ _ (by scalar_tac), hcast, ite_eq_right (fun h => hds h.symm)]

/-- Slot compaction replaces the live material array by one that holds, in each destination slot below `kept`, the material of its source slot, and nothing elsewhere, provided the first `kept` sources are in range and pairwise distinct. -/
theorem compact_receive_slots_exact
    (state : RefinedRatchet SendChain ReceiveChain Material) (sources : Std.Array Std.U8 50#usize)
    (kept : Std.U8) (hkept : kept.val ≤ 50)
    (hsrc : ∀ k, k < kept.val → (sources.val[k]!).val < 50)
    (hinj : ∀ k k', k < kept.val → k' < kept.val → (sources.val[k]!).val = (sources.val[k']!).val → k = k') :
    ∃ out, compact_receive_slots state sources kept = ok out ∧
      out.control = state.control ∧ out.send_chain = state.send_chain ∧
      out.receive_chain = state.receive_chain ∧
      ∀ d, d < 50 → out.receive_slots.val[d]! =
        if d < kept.val then state.receive_slots.val[(sources.val[d]!).val]! else core.option.Option.None := by
  obtain ⟨slots, hslots, hempty⟩ : ∃ slots, empty_material_slots Material = ok slots ∧
      ∀ i, i < 50 → slots.val[i]! = core.option.Option.None := by
    refine ⟨_, rfl, ?_⟩
    intro i hi
    change (List.replicate 50 (core.option.Option.None : core.option.Option (CachedReceiveKey Material)))[i]! = core.option.Option.None
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (List.replicate 50 (core.option.Option.None : core.option.Option (CachedReceiveKey Material))).length by simpa using hi), List.getElem_replicate, Option.getD_some]
  obtain ⟨out, result, hrun, hcontrol, hsend, hreceive, hresult⟩ :=
    compact_receive_slots_loop_exact sources kept.val state slots 0#u8 kept rfl (by simpa using hkept)
      (fun k _ hk => hsrc k (by simpa using hk))
      (fun k k' _ hk _ hk' => hinj k k' (by simpa using hk) (by simpa using hk'))
  refine ⟨{ out with receive_slots := result }, ?_, hcontrol, hsend, hreceive, ?_⟩
  · simp only [compact_receive_slots, hslots, bind_tc_ok, hrun]
    rfl
  · intro d hd
    show result.val[d]! = _
    rw [hresult d hd]
    by_cases hdk : d < kept.val
    · rw [ite_eq_left (by simp [hdk]), ite_eq_left hdk]
    · rw [ite_eq_right (by simp [hdk]), ite_eq_right hdk, hempty d hd]

/-- A future receive record satisfying the concrete control and staged-material invariants passes all publication checks. The record must name the eviction that the validator recomputes from the entry control state and start staging at the number of surviving keys; when it evicts, it must fill the cache exactly and every live entry slot must hold the key of its control sequence; the committed cache must begin with the surviving entries; and only destinations at or beyond the entry cache length are required to be empty. -/
theorem pending_receive_is_valid_true
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material) (requested : Std.U64)
    (eviction : ReceiveEviction)
    (htarget : pending.target_sequence = requested)
    (hfuture : state.control.receive_sequence.val < requested.val)
    (hevict : evict_oldest_receive_keys state.control pending.evicted =
      ok (core.option.Option.Some eviction))
    (hfirst : pending.first_slot = eviction.kept)
    (hkeptlen : eviction.state.receive_cache.len = eviction.kept)
    (hsend : pending.committed_control.send_sequence = state.control.send_sequence)
    (hreceive : pending.committed_control.receive_sequence = requested)
    (hskip : pending.skipped.val = requested.val - state.control.receive_sequence.val - 1)
    (hcap : pending.first_slot.val + pending.skipped.val ≤ 50)
    (hfull : 0 < pending.evicted.val → pending.first_slot.val + pending.skipped.val = 50)
    (hstatecap : state.control.receive_cache.len.val ≤ 50)
    (hlive : 0 < pending.evicted.val → ∀ i, i < state.control.receive_cache.len.val →
      ∃ cached : CachedReceiveKey Material,
        state.receive_slots.val[i]! = core.option.Option.Some cached ∧
        cached.sequence = state.control.receive_cache.entries.val[i]!)
    (hlen : pending.committed_control.receive_cache.len.val = pending.first_slot.val + pending.skipped.val)
    (hlookup : lookup_receive_key pending.committed_control requested = ok core.option.Option.None)
    (hprefix : ∀ i, i < pending.first_slot.val →
      pending.committed_control.receive_cache.entries.val[i]! = eviction.state.receive_cache.entries.val[i]!)
    (hempty : ∀ i, state.control.receive_cache.len.val ≤ i → i < 50 →
      state.receive_slots.val[i]! = core.option.Option.None)
    (hlast : pending.first_slot.val + pending.skipped.val < 50 →
      state.receive_slots.val[pending.first_slot.val + pending.skipped.val]! = core.option.Option.None)
    (hstaged_empty : ∀ i, i < 50 → pending.first_slot.val + pending.skipped.val ≤ i →
      pending.staged_slots.val[i]! = core.option.Option.None)
    (hstaged : ∀ j, j < pending.skipped.val → ∃ cached,
      pending.staged_slots.val[pending.first_slot.val + j]! = core.option.Option.Some cached ∧
      cached.sequence.val = state.control.receive_sequence.val + j + 1 ∧
      pending.committed_control.receive_cache.entries.val[pending.first_slot.val + j]! = cached.sequence) :
    pending_receive_is_valid state pending requested = ok true := by
  simp only [pending_receive_is_valid, RatchetState.impl.receive_sequence, RatchetState.impl.send_sequence,
    RatchetState.receive_cache_len, bind_tc_ok, htarget, ite_true,
    ite_eq_right (by scalar_tac : ¬requested ≤ state.control.receive_sequence), hevict,
    ite_eq_left hfirst, hsend, hreceive]
  obtain ⟨gap, hgap, hgapval⟩ := uscalar_sub_eq_ok requested state.control.receive_sequence (by scalar_tac)
  obtain ⟨steps, hsteps, hstepsval⟩ := uscalar_add_eq_ok (UScalar.cast UScalarTy.U64 pending.skipped) 1#u64 (by scalar_tac)
  simp only [hgap, lift, bind_tc_ok, hsteps, ite_eq_left (by scalar_tac : gap = steps), hlookup,
    BeaconcryptCore.core_option_is_some_eq_ok, Std.core.option.Option.is_some, Option.isSome,
    core.option.Option.None, Bool.false_eq_true, ite_false]
  obtain ⟨last, hlast', hlastval⟩ := uscalar_add_eq_ok (UScalar.cast UScalarTy.Usize pending.first_slot)
    (UScalar.cast UScalarTy.Usize pending.skipped) (by scalar_tac)
  have hprefix_ok := receive_control_prefix_matches_true eviction.state pending.committed_control
    0#u8 pending.first_slot (by scalar_tac) (by rw [hkeptlen, ← hfirst]; scalar_tac) (by scalar_tac)
    (fun i hi hj => (hprefix i (by scalar_tac)).symm)
  simp only [hlast', capacity_eq_ok, bind_tc_ok,
    ite_eq_right (by scalar_tac : ¬last > UScalar.cast UScalarTy.Usize 50#u64)]
  obtain ⟨expected, hexpected, hexpectedval⟩ := uscalar_add_eq_ok state.control.receive_sequence 1#u64 (by scalar_tac)
  have hstaged_ok := pending_receive_slots_are_valid_true state pending pending.first_slot expected pending.skipped
    hcap (by omega) (by scalar_tac)
    (fun i _ hj hi => hempty i hi (by omega)) (by
      intro j hj
      obtain ⟨cached, hcached, hsequence, hlogical⟩ := hstaged j hj
      exact ⟨cached, hcached, by scalar_tac, hlogical⟩)
  have hlencast : UScalar.cast UScalarTy.Usize pending.committed_control.receive_cache.len = last := by
    scalar_tac
  by_cases hev : pending.evicted > 0#u8
  · have hevpos : 0 < pending.evicted.val := by scalar_tac
    have hfull' := hfull hevpos
    have hmatch_ok := refined_receive_slots_match_control_true state 0#u8 state.control.receive_cache.len
      (by scalar_tac) (by scalar_tac) (fun i _ hi => hlive hevpos i (by scalar_tac))
    simp only [ite_eq_left hev, ite_eq_left (by scalar_tac : last = UScalar.cast UScalarTy.Usize 50#u64),
      hmatch_ok, ite_true, ite_eq_left hlencast, hprefix_ok,
      ite_eq_right (by scalar_tac : ¬last < UScalar.cast UScalarTy.Usize 50#u64), hexpected, bind_tc_ok,
      hstaged_ok]
  · simp only [ite_eq_right hev, ite_eq_left hlencast, hprefix_ok]
    by_cases hlastcap : last < UScalar.cast UScalarTy.Usize 50#u64
    · have hlastnone : state.receive_slots.val[last.val]! = core.option.Option.None := by
        have h1 : last.val = pending.first_slot.val + pending.skipped.val := by scalar_tac
        rw [h1]
        exact hlast (by scalar_tac)
      simp only [ite_eq_left hlastcap,
        array_index_bang state.receive_slots last (by scalar_tac),
        array_index_bang pending.staged_slots last (by scalar_tac), hlastnone,
        hstaged_empty last.val (by scalar_tac) (by scalar_tac),
        bind_tc_ok, core.option.Option.None, ite_false, Bool.false_eq_true, hexpected, hstaged_ok,
        BeaconcryptCore.core_option_is_some_eq_ok, Std.core.option.Option.is_some, Option.isSome,
        ↓reduceIte]
    · simp only [ite_eq_right hlastcap, hexpected, bind_tc_ok, hstaged_ok, ↓reduceIte]

end beaconcrypt_core.ratchet.refined

/-- info: 'beaconcrypt_core.ratchet.refined.pending_receive_slots_are_valid_loop_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beaconcrypt_core.ratchet.refined.pending_receive_slots_are_valid_loop_true

/-- info: 'beaconcrypt_core.ratchet.refined.refined_receive_slots_are_empty_loop_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beaconcrypt_core.ratchet.refined.refined_receive_slots_are_empty_loop_true

/-- info: 'beaconcrypt_core.ratchet.refined.pending_receive_is_valid_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beaconcrypt_core.ratchet.refined.pending_receive_is_valid_true

/-- info: 'beaconcrypt_core.ratchet.refined.refined_receive_slots_match_control_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beaconcrypt_core.ratchet.refined.refined_receive_slots_match_control_true

/-- info: 'beaconcrypt_core.ratchet.refined.compact_receive_slots_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms beaconcrypt_core.ratchet.refined.compact_receive_slots_exact

import BeaconcryptCore.Refinement.RatchetControlRestore

/-!
# Unconditional panic freedom of the ratchet control operations

The defensive capacity checks make normal return independent of the logical state invariants. These theorems quantify over arbitrary values of the extracted state types; an ordinary rejection is a normal return.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace beaconcrypt_core.ratchet.control

/-- The bounded lookup terminates without a representation invariant. -/
theorem lookup_receive_key_loop_total (st : RatchetState) (sequence : Std.U64) :
    ∀ (n : Nat) (slot remaining : Std.U8), remaining.val = n →
      ∃ r, lookup_receive_key_loop (UScalar.cast UScalarTy.Usize 50#u64)
        st sequence slot remaining = ok r := by
  intro n
  induction n with
  | zero =>
    intro slot remaining hrem
    have hzero : remaining = 0#u8 := by scalar_tac
    rw [hzero, lookup_receive_key_loop, loop.eq_def]
    simp [lookup_receive_key_loop.body]
  | succ m ih =>
    intro slot remaining hrem
    have hpos : remaining > 0#u8 := by scalar_tac
    rw [lookup_receive_key_loop, loop.eq_def]
    simp only [lookup_receive_key_loop.body, hpos, ite_true, lift, bind_tc_ok]
    by_cases hcap : 50 ≤ slot.val
    · simpa only [ite_eq_left (show UScalar.cast UScalarTy.Usize slot ≥
          UScalar.cast UScalarTy.Usize 50#u64 by scalar_tac), RustM.ok.injEq]
        using Exists.intro core.option.Option.None rfl
    · rw [ite_eq_right (by scalar_tac)]
      by_cases hlen : st.receive_cache.len.val ≤ slot.val
      · simpa only [ite_eq_left (show slot ≥ st.receive_cache.len by scalar_tac), RustM.ok.injEq]
          using Exists.intro core.option.Option.None rfl
      · rw [ite_eq_right (by scalar_tac), entries_index_eq_ok st.receive_cache slot (by omega)]
        simp only [bind_tc_ok]
        by_cases hhit : st.receive_cache.entries.val[slot.val]! = sequence
        · simp only [ite_eq_left hhit, RustM.ok.injEq, exists_eq']
        · obtain ⟨slot', hslot', hslotval⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
          obtain ⟨rem', hrem', hremval⟩ := uscalar_sub_eq_ok remaining 1#u8 (by scalar_tac)
          obtain ⟨r, hr⟩ := ih slot' rem' (by simp at hremval; omega)
          simpa only [ite_eq_right hhit, hslot', hrem', bind_tc_ok, lookup_receive_key_loop,
            lookup_receive_key_loop.body, lift] using Exists.intro r hr

/-- Lookup is safe for every extracted state, including an excessive cache length. -/
theorem lookup_receive_key_total (st : RatchetState) (sequence : Std.U64) :
    ∃ r, lookup_receive_key st sequence = ok r := by
  simpa only [lookup_receive_key_unfold] using
    lookup_receive_key_loop_total st sequence 50 0#u8 50#u8 (by simp)

/-- Planning a receive returns normally for all counters and cache lengths. -/
theorem plan_receive_until_total (st : RatchetState) (target : Std.U64) :
    ∃ p, plan_receive_until st target = ok p := by
  by_cases hle : target ≤ st.receive_sequence
  · simp only [plan_receive_until, hle, ↓reduceIte, RustM.ok.injEq, exists_eq']
  · obtain ⟨derivations, hderivations, _⟩ := uscalar_sub_eq_ok target st.receive_sequence (by scalar_tac)
    obtain ⟨skipped, hskipped, _⟩ := uscalar_sub_eq_ok derivations 1#u64 (by scalar_tac)
    simp only [plan_receive_until, hle, ↓reduceIte, hderivations, hskipped, lift, capacity_eq_ok, bind_tc_ok]
    by_cases hgap : skipped > RATCHET_MAX_GAP
    · simp only [hgap, ↓reduceIte, RustM.ok.injEq, exists_eq']
    · obtain ⟨room, hroom, _⟩ := uscalar_sub_eq_ok (UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.Usize 50#u64)) skipped (by scalar_tac)
      simp only [hgap, ↓reduceIte, hroom, bind_tc_ok]
      by_cases hfull : UScalar.cast UScalarTy.U64 st.receive_cache.len > room
      · obtain ⟨evictions, hevictions, _⟩ := uscalar_sub_eq_ok (UScalar.cast UScalarTy.U64 st.receive_cache.len) room (by scalar_tac)
        simp only [hfull, ↓reduceIte, hevictions, bind_tc_ok, RustM.ok.injEq, exists_eq']
      · simp only [hfull, ↓reduceIte, RustM.ok.injEq, exists_eq']

/-- Send advancement also returns normally at sequence exhaustion. -/
theorem advance_send_total (st : RatchetState) : ∃ r, advance_send st = ok r :=
  if h : st.send_sequence = core.num.U64.MAX then ⟨_, advance_send_max st h⟩
  else (advance_send_ok st h).imp fun _ h => h.1

/-- Target advancement also returns normally at sequence exhaustion. -/
theorem advance_receive_target_total (st : RatchetState) :
    ∃ r, advance_receive_target st = ok r :=
  if h : st.receive_sequence = core.num.U64.MAX then ⟨_, advance_receive_target_max st h⟩
  else (advance_receive_target_ok st h).imp fun _ h => h.1

/-- The empty cache constructor returns normally. -/
theorem SequenceCache.empty_total : ∃ r, SequenceCache.empty = ok r := ⟨_, rfl⟩

/-- Counter-based initialization returns normally for arbitrary persisted counters. -/
theorem RatchetState.from_counters_total (send receive : Std.U64) :
    ∃ r, RatchetState.from_counters send receive = ok r := ⟨_, rfl⟩

/-- Initialization returns normally. -/
theorem RatchetState.new_total (send : Std.U64) :
    ∃ r, RatchetState.new send = ok r := ⟨_, rfl⟩

/-- Default initialization returns normally. -/
theorem RatchetState.default_total :
    ∃ r, RatchetState.Insts.CoreDefaultDefault.default = ok r := ⟨_, rfl⟩

/-- Constructing the exhausted send key returns normally. -/
theorem SendKey.unavailable_total : ∃ r, SendKey.unavailable = ok r := ⟨_, rfl⟩

/-- Availability queries return normally. -/
theorem SendKey.is_available_total (key : SendKey) :
    ∃ r, SendKey.is_available key = ok r := ⟨_, rfl⟩

/-- Sequence queries return normally for available and unavailable keys. -/
theorem SendKey.sequence_total (key : SendKey) :
    ∃ r, SendKey.impl.sequence key = ok r := by
  cases h : key.available <;> simp [SendKey.impl.sequence, h]

/-- Finishing a send returns normally for available and unavailable keys. -/
theorem finish_send_total (key : SendKey) : ∃ r, finish_send key = ok r :=
  if h : key.available then ⟨_, finish_send_available key h⟩
  else ⟨_, finish_send_unavailable key h⟩

/-- The receive completion wrapper inherits the guarded removal's totality. -/
theorem finish_receive_total (st : RatchetState) (target : Std.U64) (slot : Std.U8)
    (authenticated : Bool) : ∃ r, finish_receive st target slot authenticated = ok r := by
  obtain ⟨r, hr⟩ := finish_receive_with_removal_ok st target slot authenticated
  simp [finish_receive, hr]

/-- Restoring a key through the wrapper returns normally. -/
theorem restore_receive_key_total (restore : RatchetRestore) (sequence : Std.U64) :
    ∃ r, restore_receive_key restore sequence = ok r := by
  obtain ⟨r, hr⟩ := restore_receive_key_with_slot_total restore sequence
  cases r <;> simp [restore_receive_key, hr, core.option.Option.map,
    restore_receive_key.closure.Insts.CoreOpsFunctionFnOnceTupleReceiveRestoreStepRatchetRestore.call_once]

/-- Peer replacement returns normally whether or not the peer matches. -/
theorem replace_ratchet_for_peer_total (requested_peer : Std.U64) (peer : PeerRatchetState)
    (replacement : RatchetState) :
    ∃ r, replace_ratchet_for_peer requested_peer peer replacement = ok r :=
  if h : requested_peer = peer.peer_id then
    ⟨_, replace_ratchet_for_peer_match requested_peer peer replacement h⟩
  else ⟨_, replace_ratchet_for_peer_other requested_peer peer replacement h⟩

/-- Peer send dispatch returns normally for every state. -/
theorem advance_send_for_peer_total (requested_peer : Std.U64) (peer : PeerRatchetState) :
    ∃ r, advance_send_for_peer requested_peer peer = ok r := by
  obtain ⟨r, hr⟩ := advance_send_total peer.ratchet
  by_cases h : requested_peer = peer.peer_id <;>
    simp [advance_send_for_peer, replace_ratchet_for_peer, SendKey.unavailable, hr, h]

/-- A bounded mutable array access returns a value and its update continuation. -/
theorem array_index_mut_eq_ok {α : Type} {n : Std.Usize} (v : Std.Array α n)
    (i : Std.Usize) (h : i.val < v.length) :
    v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  simp only [Std.Array.index_mut_usize, array_index_eq_ok v i h, bind_tc_ok]

/-- Logical entry lookup checks both the logical length and physical capacity. -/
theorem SequenceCache.entry_total (cache : SequenceCache) (slot : Std.U8) :
    ∃ result, SequenceCache.entry cache slot = ok result := by
  simp only [SequenceCache.entry, capacity_eq_ok, lift, bind_tc_ok]
  split_ifs with hlen hcap
  · simp only [array_index_eq_ok cache.entries (UScalar.cast UScalarTy.Usize slot)
      (by scalar_tac), bind_tc_ok, RustM.ok.injEq, exists_eq']
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Logical slot lookup returns normally even for inconsistent slot and length values. -/
theorem RatchetState.receive_key_at_total (state : RatchetState) (slot : Std.U8) :
    ∃ result, RatchetState.receive_key_at state slot = ok result :=
  SequenceCache.entry_total state.receive_cache slot

end beaconcrypt_core.ratchet.control

namespace BeaconcryptCore

/-- Hax-Lean v0.3.30 generates `core.option.Option.is_some` from the Rust core model as a match instead of redirecting it to Aeneas. This restates it in the redirected form that the ratchet proofs unfold. -/
theorem core_option_is_some_eq_ok {T : Type} (o : core.option.Option T) :
    core.option.Option.is_some o = ok (Std.core.option.Option.is_some o) := by
  cases o <;> rfl

end BeaconcryptCore

/-- info: 'BeaconcryptCore.core_option_is_some_eq_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.core_option_is_some_eq_ok

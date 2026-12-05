import BeaconcryptCore.Refinement.RatchetEviction
import BeaconcryptCore.Refinement.RatchetRefinement
import BeaconcryptCore.Refinement.RatchetFuturePublication

/-!
A successful checked eviction of the oldest cached receive keys from a cache of at most 50 entries keeps the ratchet counters and leaves a cache whose sequences are an ordered sublist of the original cached sequences, with exactly `kept` live entries. Unlike the exact eviction specification, this needs no premise that the cached sequences are distinct, so it applies to every structurally bounded receive control. It is an operational fact about the extracted source and adds no assumption.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.control
set_option autoImplicit false
namespace BeaconcryptCore.Computational.RawCtxEvictionWindow

/-- A successful eviction on a bounded cache keeps the counters, leaves exactly `kept` bounded live entries, keeps an ordered sublist of the cached sequences, and names `kept` pairwise distinct source slots below 50. -/
theorem evict_sublist (st : RatchetState) (count : Std.U8) (eviction : ReceiveEviction)
    (hst : st.Wf) (evicted : evict_oldest_receive_keys st count = ok (core.option.Option.Some eviction)) :
    (cacheSeqs eviction.state.receive_cache).Sublist (cacheSeqs st.receive_cache) ∧
      eviction.state.receive_cache.len = eviction.kept ∧
      eviction.state.receive_sequence = st.receive_sequence ∧
      eviction.state.send_sequence = st.send_sequence ∧
      eviction.state.Wf ∧
      (∀ k, k < eviction.kept.val → (eviction.sources.val[k]!).val < 50) ∧
      (∀ k k', k < eviction.kept.val → k' < eviction.kept.val →
        (eviction.sources.val[k]!).val = (eviction.sources.val[k']!).val → k = k') := by
  have bounded : st.receive_cache.len.val ≤ 50 := hst
  by_cases large : st.receive_cache.len.val < count.val
  · rw [evict_oldest_receive_keys_of_count_gt st count large] at evicted
    cases evicted
  obtain ⟨e, retained, checked⟩ := evict_oldest_receive_keys_of_wf st count hst (by omega)
  rw [checked] at evicted
  split at evicted
  · have same : e = eviction := by simpa using evicted
    subst same
    obtain ⟨e', retained', send, receive, length, kept, sources, entries, _⟩ :=
      retain_newer_receive_keys_spec st count hst
    rw [retained] at retained'
    have same' : e' = e := by simpa using retained'.symm
    subst same'
    have survivors : (survivorSlots st.receive_cache count.val).length ≤ 50 := by
      unfold survivorSlots
      have := List.length_filter_le (survivesEviction st.receive_cache count.val)
        (List.range st.receive_cache.len.val)
      simp only [List.length_range] at this
      omega
    have live := liveSequences_of_survivors st.receive_cache e'.state.receive_cache count.val
      (by rw [length]; omega) (by rw [length]; exact entries)
    have keptBound : e'.kept.val ≤ 50 := by omega
    have sourcesLength : e'.sources.val.length = 50 := e'.sources.property
    have entry : ∀ k, k < e'.kept.val →
        (survivorSlots st.receive_cache count.val)[k]? = some (e'.sources.val[k]!).val := by
      intro k inside
      rw [← sources, List.getElem?_map, List.getElem?_take_of_lt inside,
        List.getElem?_eq_getElem (by omega), getElem!_pos e'.sources.val k (by omega)]
      rfl
    have nodup : (survivorSlots st.receive_cache count.val).Nodup :=
      List.Nodup.filter _ List.nodup_range
    refine ⟨?_, length, receive, send, ?_, ?_, ?_⟩
    · change (liveSequences e'.state.receive_cache).Sublist (liveSequences st.receive_cache)
      rw [live]
      exact List.filter_sublist
    · change e'.state.receive_cache.len.val ≤ 50
      rw [length]
      omega
    · intro k inside
      have member := List.mem_of_getElem? (entry k inside)
      unfold survivorSlots at member
      have := List.mem_range.mp (List.mem_filter.mp member).1
      omega
    · intro k k' inside inside' same
      have left := entry k inside
      have right := entry k' inside'
      rw [same] at left
      obtain ⟨leftBound, leftEq⟩ := List.getElem?_eq_some_iff.mp left
      obtain ⟨rightBound, rightEq⟩ := List.getElem?_eq_some_iff.mp right
      exact (List.Nodup.getElem_inj_iff nodup).mp (leftEq.trans rightEq.symm)
  · cases evicted

/-- Evicting zero keys from the empty cache of fresh counters returns the same control, an all-zero source map and no kept entries. -/
theorem evict_empty (send receive : Std.U64) :
    evict_oldest_receive_keys
      { send_sequence := send, receive_sequence := receive,
        receive_cache := { entries := Std.Array.repeat 50#usize 0#u64, len := 0#u8 } } 0#u8 =
      ok (.Some
        { state :=
            { send_sequence := send, receive_sequence := receive,
              receive_cache := { entries := Std.Array.repeat 50#usize 0#u64, len := 0#u8 } },
          sources := Std.Array.repeat 50#usize 0#u8, kept := 0#u8 }) := by
  simp only [evict_oldest_receive_keys, retain_newer_receive_keys, retain_newer_receive_keys_loop, lift,
    capacity_eq_ok, bind_tc_ok,
    ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize 0#u8 > UScalar.cast UScalarTy.Usize 50#u64),
    ite_eq_right (by decide : ¬0#u8 > 0#u8)]
  rw [loop.eq_def]
  simp only [retain_newer_receive_keys_loop.body, ite_eq_right (by decide : ¬0#u8 > 0#u8),
    bind_tc_ok, show (0#u8 - 0#u8 : RustM _) = ok 0#u8 from rfl, ite_true]

/-- With an empty cache, the destinations of a future receive that skips no key are vacant. -/
theorem vacant_empty {SendChain ReceiveChain Material : Type}
    (state : ratchet.refined.RefinedRatchet SendChain ReceiveChain Material)
    (empty : state.control.receive_cache.len = 0#u8) :
    ratchet.refined.future_receive_destinations_are_vacant state 0#u8 0#u8 = ok true := by
  simp only [ratchet.refined.future_receive_destinations_are_vacant, RatchetState.receive_cache_len, empty, lift,
    capacity_eq_ok, bind_tc_ok,
    show (UScalar.cast UScalarTy.Usize 0#u8 + UScalar.cast UScalarTy.Usize 0#u8 : RustM _) = ok 0#usize from
      (uscalar_add_eq_ok _ _ (by scalar_tac)).elim
        (fun z hz => hz.1.trans (congrArg ok (by have := hz.2; scalar_tac))),
    ite_eq_right (by scalar_tac : ¬0#usize > UScalar.cast UScalarTy.Usize 50#u64),
    ite_eq_left (by scalar_tac : 0#usize ≤ UScalar.cast UScalarTy.Usize 0#u8)]

/-- A successful pending-receive validation recomputes a successful eviction from the entry control whose kept count is the first staged slot. -/
theorem pending_valid_evicts {SendChain ReceiveChain Material : Type}
    (state : ratchet.refined.RefinedRatchet SendChain ReceiveChain Material)
    (pending : ratchet.refined.PendingReceive ReceiveChain Material) (requested : Std.U64)
    (valid : ratchet.refined.pending_receive_is_valid state pending requested = ok true) :
    ∃ eviction, evict_oldest_receive_keys state.control pending.evicted = ok (.Some eviction) ∧
      pending.first_slot = eviction.kept := by
  obtain ⟨found, foundEq, -⟩ := evict_oldest_receive_keys_eq_none_iff state.control pending.evicted
  unfold ratchet.refined.pending_receive_is_valid at valid
  rw [show RatchetState.impl.receive_sequence state.control = ok state.control.receive_sequence from rfl,
    bind_tc_ok] at valid
  by_cases target : pending.target_sequence = requested
  · rw [ite_eq_left target] at valid
    by_cases past : requested ≤ state.control.receive_sequence
    · rw [ite_eq_left past] at valid
      cases valid
    · rw [ite_eq_right past, foundEq, bind_tc_ok] at valid
      cases found with
      | none => cases valid
      | some eviction =>
        by_cases first : pending.first_slot = eviction.kept
        · exact ⟨eviction, foundEq, first⟩
        · change (if pending.first_slot = eviction.kept then _ else ok false) = ok true at valid
          rw [ite_eq_right first] at valid
          cases valid
  · rw [ite_eq_right target] at valid
    cases valid

/-- A future publication with a bounded window whose staged eviction is the one recomputed from the entry control installs the committed control and final chain and keeps the send chain, with or without eviction. -/
theorem publish_prepared {SendChain ReceiveChain Material : Type}
    (state : ratchet.refined.RefinedRatchet SendChain ReceiveChain Material)
    (pending : ratchet.refined.PendingReceive ReceiveChain Material)
    (bound : pending.first_slot.val + pending.skipped.val ≤ 50)
    (evicts : ∃ eviction, evict_oldest_receive_keys state.control pending.evicted = ok (.Some eviction) ∧
      pending.first_slot = eviction.kept) :
    ∃ published, ratchet.refined.publish_future_receive state pending = ok published ∧
      published.control = pending.committed_control ∧ published.send_chain = state.send_chain ∧
      published.receive_chain = pending.final_receive_chain := by
  by_cases zero : pending.evicted.val = 0
  · obtain ⟨published, publishedEq, control, send, receive, _⟩ :=
      ratchet.refined.publish_future_receive_exact state pending bound zero
    exact ⟨published, publishedEq, control, send, receive⟩
  · obtain ⟨eviction, evictEq, first⟩ := evicts
    have bounded : state.control.Wf := by
      by_contra large
      rw [evict_oldest_receive_keys_of_over_capacity _ _
        (by simpa only [RatchetState.Wf, SequenceCache.Wf, not_le] using large)] at evictEq
      cases evictEq
    obtain ⟨-, -, -, -, -, sources, distinct⟩ := evict_sublist _ _ eviction bounded evictEq
    obtain ⟨published, publishedEq, control, send, receive, _⟩ :=
      ratchet.refined.publish_future_receive_evicting_exact state pending eviction bound (by omega) evictEq
        first sources distinct
    exact ⟨published, publishedEq, control, send, receive⟩

end BeaconcryptCore.Computational.RawCtxEvictionWindow

/-- info: 'BeaconcryptCore.Computational.RawCtxEvictionWindow.evict_sublist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxEvictionWindow.evict_sublist

/-- info: 'BeaconcryptCore.Computational.RawCtxEvictionWindow.evict_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxEvictionWindow.evict_empty

/-- info: 'BeaconcryptCore.Computational.RawCtxEvictionWindow.vacant_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxEvictionWindow.vacant_empty

/-- info: 'BeaconcryptCore.Computational.RawCtxEvictionWindow.pending_valid_evicts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxEvictionWindow.pending_valid_evicts

/-- info: 'BeaconcryptCore.Computational.RawCtxEvictionWindow.publish_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxEvictionWindow.publish_prepared

import BeaconcryptCore.Refinement.RatchetControl
import BeaconcryptCore.Model.Ratchet

/-!
# Verification of the eviction of the oldest cached receive keys

This file specifies the eviction helpers of `beaconcrypt-core/src/ratchet/control.rs`, as extracted by Aeneas: `count_older_receive_keys`, its caller `retain_newer_receive_keys` and the checked wrapper `evict_oldest_receive_keys`.

The specifications are stated on a list view of the receive cache (`liveSequences`, the same list as `cacheSeqs` in `RatchetRefinement`) and on a list-level eviction (`keepNewerSequences`) that uses the same "older count" filter as the ideal model's `Ratchet.evictOldest` (`evictOldest_map_fst`):

* `count_older_receive_keys` returns the number of cached sequences that are smaller than the given one (`count_older_receive_keys_spec`).
* `retain_newer_receive_keys` keeps, for every cache of at most 50 entries, exactly the entries with at least `count` smaller cached sequences, compacted in their slot order, records the original slot of each survivor in `sources`, and zeroes the inactive tail (`retain_newer_receive_keys_spec`).
* `evict_oldest_receive_keys` returns that eviction for a cache of at most 50 entries with pairwise distinct sequences and `count ≤ len`, where it keeps exactly `len - count` entries (`evict_oldest_receive_keys_spec`). It returns `none` exactly when the cache exceeds 50 entries, holds fewer than `count` entries, or would keep a number of entries other than `len - count` (`evict_oldest_receive_keys_eq_none_iff`); the last case needs repeated sequences.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace beaconcrypt_core.ratchet.control

/-! ## List view of the receive cache -/

/-- The sequence numbers held in the live part of a receive cache, in slot order. This is the same list as `cacheSeqs` in `RatchetRefinement`. -/
def liveSequences (c : SequenceCache) : List ℕ :=
  (List.range c.len.val).map (fun i => (c.entries.val[i]!).val)

/-- The number of sequence numbers in `l` that are smaller than `v`, that is, the rank of `v` among them. -/
def olderSequences (l : List ℕ) (v : ℕ) : ℕ :=
  l.countP (fun q => decide (q < v))

/-- Keep exactly the sequence numbers of `l` that have at least `count` smaller sequence numbers in `l`, in their order in `l`. -/
def keepNewerSequences (count : ℕ) (l : List ℕ) : List ℕ :=
  l.filter (fun v => decide (count ≤ olderSequences l v))

/-- Whether the entry in cache slot `j` survives the eviction of `count` keys: at least `count` cached sequences are smaller than it. -/
def survivesEviction (c : SequenceCache) (count : ℕ) (j : ℕ) : Bool :=
  decide (count ≤ olderSequences (liveSequences c) (c.entries.val[j]!).val)

/-- The live cache slots whose entries survive the eviction of `count` keys, in increasing order. -/
def survivorSlots (c : SequenceCache) (count : ℕ) : List ℕ :=
  (List.range c.len.val).filter (survivesEviction c count)

/-! ## Connection with the ideal model -/

/-- The model's rank of an index among the stored keys is the rank of that index among the stored indices. -/
theorem olderCount_eq_olderSequences {MK : Type} (l : List (ℕ × MK)) (i : ℕ) :
    Ratchet.olderCount l i = olderSequences (l.map Prod.fst) i := by
  unfold Ratchet.olderCount olderSequences
  rw [List.countP_map]
  rfl

/-- The indices that survive the model's eviction are exactly the indices kept by `keepNewerSequences`, in the same order. -/
theorem evictOldest_map_fst {MK : Type} (count : ℕ) (l : List (ℕ × MK)) :
    (Ratchet.evictOldest count l).map Prod.fst = keepNewerSequences count (l.map Prod.fst) := by
  unfold Ratchet.evictOldest keepNewerSequences
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [olderCount_eq_olderSequences]

/-- Evicting zero keys keeps every sequence number. -/
theorem keepNewerSequences_zero (l : List ℕ) : keepNewerSequences 0 l = l := by
  unfold keepNewerSequences
  exact List.filter_eq_self.2 (fun _ _ => by simp)

/-- With pairwise distinct sequence numbers, evicting `count` keys removes exactly `min count l.length` of them. -/
theorem length_keepNewerSequences {l : List ℕ} (hl : l.Nodup) (count : ℕ) :
    (keepNewerSequences count l).length = l.length - count := by
  have hmap : (l.map (fun v => (v, ()))).map Prod.fst = l := by
    simp [List.map_map, Function.comp_def]
  have hlen := Ratchet.length_evictOldest (MK := Unit) (l := l.map (fun v => (v, ())))
    (by rw [hmap]; exact hl) count
  have hfst := evictOldest_map_fst count (l.map (fun v => (v, ())))
  rw [hmap] at hfst
  rw [← hfst, List.length_map, hlen, List.length_map]

/-- Reading the survivors' entries in slot order gives the list-level eviction of the live sequences. -/
theorem survivorSlots_map (c : SequenceCache) (count : ℕ) :
    (survivorSlots c count).map (fun j => (c.entries.val[j]!).val) =
      keepNewerSequences count (liveSequences c) := by
  unfold survivorSlots keepNewerSequences
  conv_rhs => rw [liveSequences]
  rw [List.filter_map]
  rfl

/-! ## Auxiliary facts -/

/-- One unfolding of the generic Rust loop combinator. -/
private theorem loop_unfold' {α β : Type} (body : α → RustM (ControlFlow α β)) (x : α) :
    Std.loop body x = (body x >>= fun r =>
      match r with
      | ControlFlow.cont y => Std.loop body y
      | ControlFlow.done v => ok v) := by
  conv_lhs => rw [Std.loop]
  cases body x <;> rfl

/-- Reading a slot below the capacity of a 50-element array succeeds. -/
private theorem array50_index_eq_ok {α : Type} [Inhabited α] (a : Std.Array α 50#usize)
    (i : Std.U8) (h : i.val < 50) :
    a.index_usize (UScalar.cast UScalarTy.Usize i) = ok a.val[i.val]! := by
  have hidx : (UScalar.cast UScalarTy.Usize i).val < a.length := by
    simp_scalar
  rw [array_index_eq_ok _ _ hidx]
  have hcast : (UScalar.cast UScalarTy.Usize i).val = i.val := by simp_scalar
  have hlt : i.val < (a.val).length := by
    simpa only [Std.Array.length_eq, UScalar.ofNatCore_val_eq] using h
  simp [hcast, List.getElem?_eq_getElem hlt]

/-- The underlying list of a 50-element array has length 50. -/
private theorem array50_length {α : Type} (a : Std.Array α 50#usize) : a.val.length = 50 := by
  simpa only [UScalar.ofNatCore_val_eq] using a.property

/-- Mapping a list's checked reads over its first `k` indices gives its first `k` elements. -/
private theorem map_range_getElem!_eq_take {α : Type} [Inhabited α] (l : List α) (k : ℕ)
    (h : k ≤ l.length) : (List.range k).map (fun i => l[i]!) = l.take k := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]

/-- Overwriting position `k` and keeping the first `k + 1` elements appends the new value to the first `k` elements. -/
private theorem take_succ_set {α : Type} (l : List α) (k : ℕ) (x : α) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp),
    List.getElem?_set_self h]
  rfl

/-- Overwriting position `k` leaves every other position unchanged. -/
private theorem getElem!_set_of_ne {α : Type} [Inhabited α] (l : List α) (k j : ℕ) (x : α)
    (h : k ≠ j) : (l.set k x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]

/-- The survivors among the first `slot + 1` slots extend the survivors among the first `slot` slots by `slot` exactly when the entry in `slot` survives. -/
private theorem survivors_succ (c : SequenceCache) (count slot : ℕ) :
    (List.range (slot + 1)).filter (survivesEviction c count) =
      (List.range slot).filter (survivesEviction c count) ++
        (if survivesEviction c count slot then [slot] else []) := by
  rw [List.range_succ, List.filter_append]
  by_cases h : survivesEviction c count slot <;> simp [h]

/-! ## Counting the older cached keys -/

/-- The counting loop, started at `slot` with `remaining` steps left and `older` keys counted so far, adds the number of scanned slots whose entry is smaller than `sequence`. -/
theorem count_older_receive_keys_loop_spec (a : Std.Array Std.U64 50#usize) (sequence : Std.U64) :
    ∀ (n : ℕ) (slot remaining older : Std.U8), remaining.val = n → slot.val + n ≤ 50 →
      older.val + n ≤ 255 →
      ∃ r, count_older_receive_keys_loop a sequence slot remaining older = ok r ∧
        r.val = older.val + (List.range' slot.val n).countP
          (fun i => decide ((a.val[i]!).val < sequence.val)) := by
  intro n
  induction n with
  | zero =>
    intro slot remaining older hrem _ _
    have hzero : remaining = 0#u8 := by scalar_tac
    subst hzero
    rw [count_older_receive_keys_loop, loop_unfold']
    simp [count_older_receive_keys_loop.body]
  | succ m ih =>
    intro slot remaining older hrem hslot holder
    have hpos : remaining > 0#u8 := by scalar_tac
    rw [count_older_receive_keys_loop, loop_unfold']
    dsimp only
    rw [count_older_receive_keys_loop.body]
    simp only [ite_eq_left hpos, lift, capacity_eq_ok, bind_tc_ok]
    rw [ite_eq_right (by scalar_tac), array50_index_eq_ok a slot (by omega)]
    simp only [bind_tc_ok]
    obtain ⟨slot', hslot', hslot'val⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨rem', hrem', hrem'val⟩ := uscalar_sub_eq_ok remaining 1#u8 (by scalar_tac)
    have hslot'v : slot'.val = slot.val + 1 := by simpa using hslot'val
    have hrem'v : rem'.val = m := by simp at hrem'val; omega
    by_cases hlt : (a.val[slot.val]!).val < sequence.val
    · obtain ⟨older', holder', holder'val⟩ := uscalar_add_eq_ok older 1#u8 (by scalar_tac)
      have holder'v : older'.val = older.val + 1 := by simpa using holder'val
      rw [ite_eq_left (by scalar_tac), holder']
      simp only [bind_tc_ok, hslot', hrem']
      obtain ⟨r, hr, hrval⟩ := ih slot' rem' older' hrem'v (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrval, List.range'_succ, List.countP_cons_of_pos (by simpa using hlt), hslot'v,
        holder'v]
      omega
    · rw [ite_eq_right (by scalar_tac)]
      simp only [bind_tc_ok, hslot', hrem']
      obtain ⟨r, hr, hrval⟩ := ih slot' rem' older hrem'v (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrval, List.range'_succ, List.countP_cons_of_neg (by simpa using hlt), hslot'v]

/-- On a cache of at most 50 entries, `count_older_receive_keys` returns the number of cached sequences that are smaller than `sequence`. -/
theorem count_older_receive_keys_spec (st : RatchetState) (sequence : Std.U64) (hst : st.Wf) :
    ∃ r, count_older_receive_keys st sequence = ok r ∧
      r.val = olderSequences (liveSequences st.receive_cache) sequence.val := by
  simp only [RatchetState.Wf, SequenceCache.Wf] at hst
  obtain ⟨r, hr, hrval⟩ := count_older_receive_keys_loop_spec st.receive_cache.entries sequence
    st.receive_cache.len.val 0#u8 st.receive_cache.len 0#u8 rfl (by simp; omega)
    (by simp; omega)
  refine ⟨r, hr, ?_⟩
  rw [hrval, olderSequences, liveSequences, List.countP_map, List.range_eq_range']
  simp only [UScalar.ofNatCore_val_eq, zero_add]
  rfl

/-! ## Retaining the newer cached keys -/

/-- The retaining loop, started at `slot` with `remaining` steps left and `kept` survivors compacted so far, finishes with every survivor of the cache compacted in slot order, the original slot of each survivor in `sources`, and a zero inactive tail. -/
theorem retain_newer_receive_keys_loop_spec (i i1 : Std.U64) (c : SequenceCache)
    (count : Std.U8) (hlen : c.len.val ≤ 50) :
    ∀ (n : ℕ) (entries : Std.Array Std.U64 50#usize) (sources : Std.Array Std.U8 50#usize)
      (kept slot remaining : Std.U8), remaining.val = n → slot.val + n = c.len.val →
      kept.val = ((List.range slot.val).filter (survivesEviction c count.val)).length →
      (sources.val.take kept.val).map (fun s => s.val) =
        (List.range slot.val).filter (survivesEviction c count.val) →
      entries.val.take kept.val =
        ((List.range slot.val).filter (survivesEviction c count.val)).map
          (fun j => c.entries.val[j]!) →
      (∀ j, kept.val ≤ j → j < 50 → entries.val[j]! = 0#u64 ∧ sources.val[j]! = 0#u8) →
      ∃ e, retain_newer_receive_keys_loop i i1 c.entries c.len count entries sources kept slot
          remaining = ok (core.option.Option.Some e) ∧
        e.state.send_sequence = i ∧ e.state.receive_sequence = i1 ∧
        e.state.receive_cache.len = e.kept ∧
        e.kept.val = (survivorSlots c count.val).length ∧
        (e.sources.val.take e.kept.val).map (fun s => s.val) = survivorSlots c count.val ∧
        e.state.receive_cache.entries.val.take e.kept.val =
          (survivorSlots c count.val).map (fun j => c.entries.val[j]!) ∧
        (∀ j, e.kept.val ≤ j → j < 50 →
          e.state.receive_cache.entries.val[j]! = 0#u64 ∧ e.sources.val[j]! = 0#u8) := by
  intro n
  induction n with
  | zero =>
    intro entries sources kept slot remaining hrem hslot hkept hsrc hent htail
    have hzero : remaining = 0#u8 := by scalar_tac
    subst hzero
    have hs : slot.val = c.len.val := by omega
    rw [retain_newer_receive_keys_loop, loop_unfold']
    simp only [retain_newer_receive_keys_loop.body]
    simp only [show ¬ (0#u8 > 0#u8) by scalar_tac, ite_false, bind_tc_ok]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, htail⟩
    · simpa [survivorSlots, hs] using hkept
    · simpa [survivorSlots, hs] using hsrc
    · simpa [survivorSlots, hs] using hent
  | succ m ih =>
    intro entries sources kept slot remaining hrem hslot hkept hsrc hent htail
    have hkeptle : kept.val ≤ slot.val := by
      rw [hkept]
      exact (List.length_filter_le _ _).trans (by simp)
    have hpos : remaining > 0#u8 := by scalar_tac
    rw [retain_newer_receive_keys_loop, loop_unfold']
    dsimp only
    rw [retain_newer_receive_keys_loop.body]
    simp only [ite_eq_left hpos, lift, capacity_eq_ok, bind_tc_ok]
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac),
      array50_index_eq_ok c.entries slot (by omega)]
    simp only [bind_tc_ok]
    obtain ⟨older, holder, holderval⟩ := count_older_receive_keys_spec
      { send_sequence := i, receive_sequence := i1,
        receive_cache := { entries := c.entries, len := c.len } }
      c.entries.val[slot.val]! (by simp only [RatchetState.Wf, SequenceCache.Wf]; omega)
    rw [holder]
    simp only [bind_tc_ok]
    obtain ⟨slot', hslot', hslot'val⟩ := uscalar_add_eq_ok slot 1#u8 (by scalar_tac)
    obtain ⟨rem', hrem', hrem'val⟩ := uscalar_sub_eq_ok remaining 1#u8 (by scalar_tac)
    have hslot'v : slot'.val = slot.val + 1 := by simpa using hslot'val
    have hrem'v : rem'.val = m := by simp at hrem'val; omega
    have hsurv : survivesEviction c count.val slot.val = decide (count.val ≤ older.val) := by
      rw [holderval]
      rfl
    have hsucc := survivors_succ c count.val slot.val
    by_cases hkeep : count.val ≤ older.val
    · have hsv : survivesEviction c count.val slot.val = true := by simp [hsurv, hkeep]
      rw [hsv, ite_eq_left rfl] at hsucc
      have hk50 : kept.val < 50 := by omega
      have hck : (UScalar.cast UScalarTy.Usize kept).val = kept.val := by simp_scalar
      have hbe : (UScalar.cast UScalarTy.Usize kept).val < entries.length := by simp_scalar
      have hbs : (UScalar.cast UScalarTy.Usize kept).val < sources.length := by simp_scalar
      obtain ⟨kept', hkept', hkept'val⟩ := uscalar_add_eq_ok kept 1#u8 (by scalar_tac)
      have hkept'v : kept'.val = kept.val + 1 := by simpa using hkept'val
      rw [ite_eq_left (by scalar_tac), array_update_eq_ok _ _ _ hbe]
      simp only [bind_tc_ok]
      rw [array_update_eq_ok _ _ _ hbs]
      simp only [bind_tc_ok, hkept', hslot', hrem']
      have hel : kept.val < entries.val.length := by rw [array50_length]; omega
      have hsl : kept.val < sources.val.length := by rw [array50_length]; omega
      refine ih _ _ kept' slot' rem' hrem'v (by omega) ?_ ?_ ?_ ?_
      · rw [hslot'v, hsucc, List.length_append, ← hkept, hkept'v]
        rfl
      · rw [hslot'v, hsucc, hkept'v, Std.Array.set_val_eq, hck, take_succ_set _ _ _ hsl,
          List.map_append, hsrc]
        rfl
      · rw [hslot'v, hsucc, hkept'v, Std.Array.set_val_eq, hck, take_succ_set _ _ _ hel,
          List.map_append, hent]
        rfl
      · intro j h1 h2
        rw [Std.Array.set_val_eq, Std.Array.set_val_eq, hck,
          getElem!_set_of_ne _ _ _ _ (by omega), getElem!_set_of_ne _ _ _ _ (by omega)]
        exact htail j (by omega) h2
    · have hsv : survivesEviction c count.val slot.val = false := by simp [hsurv, hkeep]
      rw [hsv] at hsucc
      simp only [Bool.false_eq_true, ite_false, List.append_nil] at hsucc
      rw [ite_eq_right (by scalar_tac)]
      simp only [bind_tc_ok, hslot', hrem']
      refine ih entries sources kept slot' rem' hrem'v (by omega) ?_ ?_ ?_ htail
      · rw [hslot'v, hsucc, ← hkept]
      · rw [hslot'v, hsucc, hsrc]
      · rw [hslot'v, hsucc, hent]

/-- On a cache of at most 50 entries, `retain_newer_receive_keys` always returns an eviction. It keeps the ratchet counters, keeps exactly the entries with at least `count` smaller cached sequences, compacted into the leading slots in their original slot order, names the original slot of each survivor in `sources`, and zeroes the inactive tails of the entries and sources arrays. -/
theorem retain_newer_receive_keys_spec (st : RatchetState) (count : Std.U8) (hst : st.Wf) :
    ∃ e, retain_newer_receive_keys st count = ok (core.option.Option.Some e) ∧
      e.state.send_sequence = st.send_sequence ∧
      e.state.receive_sequence = st.receive_sequence ∧
      e.state.receive_cache.len = e.kept ∧
      e.kept.val = (survivorSlots st.receive_cache count.val).length ∧
      (e.sources.val.take e.kept.val).map (fun s => s.val) =
        survivorSlots st.receive_cache count.val ∧
      e.state.receive_cache.entries.val.take e.kept.val =
        (survivorSlots st.receive_cache count.val).map
          (fun j => st.receive_cache.entries.val[j]!) ∧
      (∀ j, e.kept.val ≤ j → j < 50 →
        e.state.receive_cache.entries.val[j]! = 0#u64 ∧ e.sources.val[j]! = 0#u8) := by
  simp only [RatchetState.Wf, SequenceCache.Wf] at hst
  have hrep64 : ∀ j : ℕ, j < 50 → (Std.Array.repeat 50#usize 0#u64).val[j]! = 0#u64 := by
    intro j hj
    rw [Std.Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp only [UScalar.ofNatCore_val_eq, hj, ite_true, Option.getD_some]
  have hrep8 : ∀ j : ℕ, j < 50 → (Std.Array.repeat 50#usize 0#u8).val[j]! = 0#u8 := by
    intro j hj
    rw [Std.Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    simp only [UScalar.ofNatCore_val_eq, hj, ite_true, Option.getD_some]
  exact retain_newer_receive_keys_loop_spec st.send_sequence st.receive_sequence
    st.receive_cache count hst st.receive_cache.len.val _ _ 0#u8 0#u8 st.receive_cache.len rfl
    (by simp) (by simp) (by simp) (by simp) (fun j _ h2 => ⟨hrep64 j h2, hrep8 j h2⟩)

/-- The live sequences of a cache compacted from the survivor slots are the list-level eviction of the original live sequences. -/
theorem liveSequences_of_survivors (c c' : SequenceCache) (count : ℕ) (hc' : c'.len.val ≤ 50)
    (hent : c'.entries.val.take c'.len.val =
      (survivorSlots c count).map (fun j => c.entries.val[j]!)) :
    liveSequences c' = keepNewerSequences count (liveSequences c) := by
  have htake := map_range_getElem!_eq_take c'.entries.val c'.len.val
    (by rw [array50_length]; exact hc')
  rw [← survivorSlots_map]
  unfold liveSequences
  have hsplit : (List.range c'.len.val).map (fun i => (c'.entries.val[i]!).val) =
      ((List.range c'.len.val).map (fun i => c'.entries.val[i]!)).map (fun x => x.val) := by
    rw [List.map_map]
    rfl
  rw [hsplit, htake, hent, List.map_map]
  rfl

/-! ## The checked eviction -/

/-- A cache beyond the capacity of 50 entries is rejected as malformed. -/
theorem evict_oldest_receive_keys_of_over_capacity (st : RatchetState) (count : Std.U8)
    (h : 50 < st.receive_cache.len.val) :
    evict_oldest_receive_keys st count = ok core.option.Option.None := by
  simp only [evict_oldest_receive_keys, lift, capacity_eq_ok, bind_tc_ok]
  rw [ite_eq_left (by scalar_tac)]

/-- Evicting more keys than the cache holds is rejected as malformed. -/
theorem evict_oldest_receive_keys_of_count_gt (st : RatchetState) (count : Std.U8)
    (h : st.receive_cache.len.val < count.val) :
    evict_oldest_receive_keys st count = ok core.option.Option.None := by
  by_cases hcap : 50 < st.receive_cache.len.val
  · exact evict_oldest_receive_keys_of_over_capacity st count hcap
  · simp only [evict_oldest_receive_keys, lift, capacity_eq_ok, bind_tc_ok]
    rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]

/-- On a cache of at most 50 entries and `count ≤ len`, the checked eviction returns the eviction of `retain_newer_receive_keys` exactly when it keeps `len - count` entries, and `none` otherwise. -/
theorem evict_oldest_receive_keys_of_wf (st : RatchetState) (count : Std.U8) (hst : st.Wf)
    (hcount : count.val ≤ st.receive_cache.len.val) :
    ∃ e, retain_newer_receive_keys st count = ok (core.option.Option.Some e) ∧
      evict_oldest_receive_keys st count =
        ok (if e.kept.val = st.receive_cache.len.val - count.val then
          core.option.Option.Some e else core.option.Option.None) := by
  have hst' : st.receive_cache.len.val ≤ 50 := hst
  obtain ⟨e, he, -⟩ := retain_newer_receive_keys_spec st count hst
  refine ⟨e, he, ?_⟩
  obtain ⟨d, hd, hdval⟩ := uscalar_sub_eq_ok st.receive_cache.len count (by scalar_tac)
  simp only [evict_oldest_receive_keys, lift, capacity_eq_ok, bind_tc_ok]
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), he]
  simp only [bind_tc_ok, hd]
  by_cases hk : e.kept.val = st.receive_cache.len.val - count.val
  · rw [ite_eq_left (by scalar_tac), ite_eq_left hk]
  · rw [ite_eq_right (by scalar_tac), ite_eq_right hk]

/-- **Exact rejection condition.**  The checked eviction never fails, and it returns `none` exactly when the cache exceeds 50 entries, holds fewer than `count` entries, or would keep a number of entries other than `len - count` (which requires repeated sequences, `length_keepNewerSequences`). -/
theorem evict_oldest_receive_keys_eq_none_iff (st : RatchetState) (count : Std.U8) :
    ∃ o, evict_oldest_receive_keys st count = ok o ∧
      (o = core.option.Option.None ↔
        50 < st.receive_cache.len.val ∨ st.receive_cache.len.val < count.val ∨
          (keepNewerSequences count.val (liveSequences st.receive_cache)).length ≠
            st.receive_cache.len.val - count.val) := by
  by_cases hcap : 50 < st.receive_cache.len.val
  · exact ⟨_, evict_oldest_receive_keys_of_over_capacity st count hcap,
      by simp [hcap]⟩
  · by_cases hgt : st.receive_cache.len.val < count.val
    · exact ⟨_, evict_oldest_receive_keys_of_count_gt st count hgt, by simp [hgt]⟩
    · have hst : st.Wf := by simp only [RatchetState.Wf, SequenceCache.Wf]; omega
      obtain ⟨e, he, hev⟩ := evict_oldest_receive_keys_of_wf st count hst (by omega)
      obtain ⟨e', he', -, -, -, hkept, -⟩ := retain_newer_receive_keys_spec st count hst
      rw [he] at he'
      have hee : e = e' := by simpa using he'
      subst hee
      have hlen : (keepNewerSequences count.val (liveSequences st.receive_cache)).length =
          e.kept.val := by
        rw [← survivorSlots_map, List.length_map, hkept]
      refine ⟨_, hev, ?_⟩
      rw [hlen]
      by_cases hk : e.kept.val = st.receive_cache.len.val - count.val
      · simp [hk, hcap, hgt]
      · simp [hk]

/-- **Eviction of the oldest cached keys.**  On a cache of at most 50 entries with pairwise distinct sequences and `count ≤ len`, the checked eviction succeeds. It keeps the ratchet counters and exactly `len - count` entries; its live sequences are the list-level eviction of the original live sequences (the entries with at least `count` smaller cached sequences, in their original order, matching `Ratchet.evictOldest` by `evictOldest_map_fst`); `sources` names, in increasing order, the original slot of each survivor, whose entry moves to the corresponding leading slot; and the inactive tails of the entries and sources arrays are zero. -/
theorem evict_oldest_receive_keys_spec (st : RatchetState) (count : Std.U8) (hst : st.Wf)
    (hnodup : (liveSequences st.receive_cache).Nodup)
    (hcount : count.val ≤ st.receive_cache.len.val) :
    ∃ e, evict_oldest_receive_keys st count = ok (core.option.Option.Some e) ∧
      e.state.send_sequence = st.send_sequence ∧
      e.state.receive_sequence = st.receive_sequence ∧
      e.state.receive_cache.len = e.kept ∧
      e.kept.val = st.receive_cache.len.val - count.val ∧
      liveSequences e.state.receive_cache =
        keepNewerSequences count.val (liveSequences st.receive_cache) ∧
      (e.sources.val.take e.kept.val).map (fun s => s.val) =
        survivorSlots st.receive_cache count.val ∧
      e.state.receive_cache.entries.val.take e.kept.val =
        (e.sources.val.take e.kept.val).map (fun s => st.receive_cache.entries.val[s.val]!) ∧
      (∀ j, e.kept.val ≤ j → j < 50 →
        e.state.receive_cache.entries.val[j]! = 0#u64 ∧ e.sources.val[j]! = 0#u8) := by
  have hst' : st.receive_cache.len.val ≤ 50 := hst
  obtain ⟨e, he, hev⟩ := evict_oldest_receive_keys_of_wf st count hst hcount
  obtain ⟨e', he', hsend, hrecv, hclen, hkept, hsrc, hent, htail⟩ :=
    retain_newer_receive_keys_spec st count hst
  rw [he] at he'
  have hee : e = e' := by simpa using he'
  subst hee
  have hk : e.kept.val = st.receive_cache.len.val - count.val := by
    rw [hkept, ← List.length_map (f := fun j => (st.receive_cache.entries.val[j]!).val),
      survivorSlots_map, length_keepNewerSequences hnodup, liveSequences, List.length_map,
      List.length_range]
  rw [ite_eq_left hk] at hev
  refine ⟨e, hev, hsend, hrecv, hclen, hk, ?_, hsrc, ?_, htail⟩
  · exact liveSequences_of_survivors st.receive_cache e.state.receive_cache count.val
      (by rw [hclen]; omega) (by rw [hclen, hent])
  · rw [hent, ← hsrc, List.map_map]
    rfl

/-- Evicting zero keys from a cache of at most 50 entries always succeeds, keeps every entry in place and only zeroes the inactive tail. -/
theorem evict_oldest_receive_keys_zero (st : RatchetState) (hst : st.Wf) :
    ∃ e, evict_oldest_receive_keys st 0#u8 = ok (core.option.Option.Some e) ∧
      e.state.send_sequence = st.send_sequence ∧
      e.state.receive_sequence = st.receive_sequence ∧
      e.state.receive_cache.len = st.receive_cache.len ∧
      e.kept = st.receive_cache.len ∧
      e.state.receive_cache.entries.val.take st.receive_cache.len.val =
        st.receive_cache.entries.val.take st.receive_cache.len.val ∧
      (∀ j, st.receive_cache.len.val ≤ j → j < 50 →
        e.state.receive_cache.entries.val[j]! = 0#u64) := by
  have hst' : st.receive_cache.len.val ≤ 50 := hst
  have hall : survivorSlots st.receive_cache (0#u8).val = List.range st.receive_cache.len.val := by
    unfold survivorSlots
    exact List.filter_eq_self.2 (fun _ _ => by simp [survivesEviction])
  obtain ⟨e, he, hev⟩ := evict_oldest_receive_keys_of_wf st 0#u8 hst (by simp)
  obtain ⟨e', he', hsend, hrecv, hclen, hkept, -, hent, htail⟩ :=
    retain_newer_receive_keys_spec st 0#u8 hst
  rw [he] at he'
  have hee : e = e' := by simpa using he'
  subst hee
  rw [hall, List.length_range] at hkept
  have hk : e.kept = st.receive_cache.len := by scalar_tac
  rw [ite_eq_left (by simp [hkept])] at hev
  refine ⟨e, hev, hsend, hrecv, by rw [hclen, hk], hk, ?_, ?_⟩
  · rw [← hkept, hent, hall, hkept,
      map_range_getElem!_eq_take _ _ (by rw [array50_length]; exact hst')]
  · intro j h1 h2
    exact (htail j (by omega) h2).1

end beaconcrypt_core.ratchet.control

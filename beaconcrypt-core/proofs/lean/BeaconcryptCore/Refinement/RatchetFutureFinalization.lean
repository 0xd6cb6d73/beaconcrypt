import BeaconcryptCore.Refinement.RatchetFutureAdmission

/-! The last future-receive KDF response validates the completed private transaction and requests authentication using the exact ideal target material. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open beaconcrypt_core.ratchet.control

set_option maxHeartbeats 1000000
set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace beaconcrypt_core.ratchet.concrete

variable {AD PT CT Context : Type}

/-! ## Facts about an admitted eviction -/

/-- The rank of `v + 1` among the cached sequence numbers of a represented control state is the rank of index `v` among the stored abstract keys. -/
theorem control_olderSequences_succ
    {cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT}
    {origin : ratchet.RatchetChain}
    {receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial}
    {st : RatchetState} (hR : Refines cr origin receive st) (v : ℕ) :
    olderSequences (liveSequences st.receive_cache) (v + 1) = Ratchet.olderCount receive.skipped v := by
  have hm : receive.skipped.map (fun p => p.1 + 1) = (receive.skipped.map Prod.fst).map (· + 1) := by
    rw [List.map_map]
    rfl
  rw [← cacheSeqs_eq_liveSequences, olderSequences_perm hR.cache, hm, olderSequences_map_succ,
    ← olderCount_eq_olderSequences]

/-- **Facts about a successful eviction.**  On a control state with at most 50 entries and pairwise distinct sequence numbers, a successful production eviction of `count ≤ len` oldest keys keeps exactly `len - count` entries, and its live sequences are the list-level eviction of the entry's live sequences. For every surviving slot `i`, `sources[i]` names a live entry slot that survives the eviction and whose entry moved to `i`; distinct surviving slots have distinct sources; every surviving live entry slot is the source of some surviving slot; and evicting nothing keeps every slot in place. -/
theorem evict_oldest_receive_keys_facts {st : RatchetState} {count : Std.U8} {eviction : ReceiveEviction}
    (hwf : st.Wf) (hnodup : (liveSequences st.receive_cache).Nodup)
    (hevict : evict_oldest_receive_keys st count = ok (core.option.Option.Some eviction))
    (hcount : count.val ≤ st.receive_cache.len.val) :
    eviction.kept.val = st.receive_cache.len.val - count.val ∧
    liveSequences eviction.state.receive_cache =
      keepNewerSequences count.val (liveSequences st.receive_cache) ∧
    (∀ i, i < eviction.kept.val →
      (eviction.sources.val[i]!).val < st.receive_cache.len.val ∧
      eviction.state.receive_cache.entries.val[i]! =
        st.receive_cache.entries.val[(eviction.sources.val[i]!).val]! ∧
      survivesEviction st.receive_cache count.val (eviction.sources.val[i]!).val = true) ∧
    (∀ i i', i < eviction.kept.val → i' < eviction.kept.val →
      (eviction.sources.val[i]!).val = (eviction.sources.val[i']!).val → i = i') ∧
    (∀ j, j < st.receive_cache.len.val → survivesEviction st.receive_cache count.val j = true →
      ∃ i, i < eviction.kept.val ∧ (eviction.sources.val[i]!).val = j) ∧
    (count.val = 0 → ∀ i, i < eviction.kept.val → (eviction.sources.val[i]!).val = i) := by
  obtain ⟨e, he, -, -, hlen, hkept, hlive, hsrc, hent, -⟩ :=
    evict_oldest_receive_keys_spec st count hwf hnodup hcount
  have hee : e = eviction := by
    have h2 := hevict
    rw [he] at h2
    simpa using h2
  subst hee
  have hst : st.receive_cache.len.val ≤ 50 := hwf
  have h50 : e.sources.val.length = 50 := by
    simpa only [UScalar.ofNatCore_val_eq] using e.sources.property
  have h50e : e.state.receive_cache.entries.val.length = 50 := by
    simpa only [UScalar.ofNatCore_val_eq] using e.state.receive_cache.entries.property
  have hk50 : e.kept.val ≤ 50 := by omega
  set S := survivorSlots st.receive_cache count.val with hSdef
  have hSlen : S.length = e.kept.val := by
    rw [← hsrc, List.length_map, List.length_take, h50]
    omega
  have hSi : ∀ i (hi : i < e.kept.val), (e.sources.val[i]!).val = S[i]'(by omega) := by
    intro i hi
    have hl : i < ((e.sources.val.take e.kept.val).map (fun s => s.val)).length := by
      simp [h50]
      omega
    have := List.getElem_of_eq hsrc hl
    rw [List.getElem_map, List.getElem_take] at this
    rw [getElem!_pos e.sources.val i (by omega)]
    exact this
  have hmemS : ∀ j, j ∈ S ↔ j < st.receive_cache.len.val ∧ survivesEviction st.receive_cache count.val j = true := by
    intro j
    simp [hSdef, survivorSlots, List.mem_filter, List.mem_range]
  have hnodupS : S.Nodup := List.nodup_range.filter _
  refine ⟨hkept, hlive, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hiS : i < S.length := by omega
    have hmem := (hmemS _).1 (List.getElem_mem hiS)
    refine ⟨by rw [hSi i hi]; exact hmem.1, ?_, by rw [hSi i hi]; exact hmem.2⟩
    have hl : i < (e.state.receive_cache.entries.val.take e.kept.val).length := by
      simp [h50e]
      omega
    have := List.getElem_of_eq hent hl
    rw [List.getElem_map, List.getElem_take, List.getElem_take] at this
    rw [getElem!_pos e.state.receive_cache.entries.val i (by omega),
      getElem!_pos e.sources.val i (by omega)]
    exact this
  · intro i i' hi hi' heq
    rw [hSi i hi, hSi i' hi'] at heq
    exact (List.Nodup.getElem_inj_iff hnodupS).1 heq
  · intro j hj hsurv
    obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.1 ((hmemS j).2 ⟨hj, hsurv⟩)
    exact ⟨i, by omega, by rw [hSi i (by omega)]; exact hij⟩
  · intro hzero i hi
    have hall : S = List.range st.receive_cache.len.val := by
      rw [hSdef]
      unfold survivorSlots
      exact List.filter_eq_self.2 (fun _ _ => by simp [survivesEviction, hzero])
    rw [hSi i hi]
    simp only [hall, List.getElem_range]

/-- **Facts about an admitted eviction.**  The facts of `evict_oldest_receive_keys_facts` hold for the eviction admitted from any represented control state. -/
theorem EvictionRefines.facts
    {cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT}
    {origin : ratchet.RatchetChain}
    {receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial}
    {st : RatchetState} {count : Std.U8} {eviction : ReceiveEviction}
    (hR : Refines cr origin receive st) (h : EvictionRefines st count eviction)
    (hcount : count.val ≤ st.receive_cache.len.val) :
    eviction.kept.val = st.receive_cache.len.val - count.val ∧
    liveSequences eviction.state.receive_cache =
      keepNewerSequences count.val (liveSequences st.receive_cache) ∧
    (∀ i, i < eviction.kept.val →
      (eviction.sources.val[i]!).val < st.receive_cache.len.val ∧
      eviction.state.receive_cache.entries.val[i]! =
        st.receive_cache.entries.val[(eviction.sources.val[i]!).val]! ∧
      survivesEviction st.receive_cache count.val (eviction.sources.val[i]!).val = true) ∧
    (∀ i i', i < eviction.kept.val → i' < eviction.kept.val →
      (eviction.sources.val[i]!).val = (eviction.sources.val[i']!).val → i = i') ∧
    (∀ j, j < st.receive_cache.len.val → survivesEviction st.receive_cache count.val j = true →
      ∃ i, i < eviction.kept.val ∧ (eviction.sources.val[i]!).val = j) ∧
    (count.val = 0 → ∀ i, i < eviction.kept.val → (eviction.sources.val[i]!).val = i) :=
  evict_oldest_receive_keys_facts hR.wf (control_liveSequences_nodup hR) h.evict hcount

/-- A cached entry slot of a represented kernel survives the eviction of `count` keys exactly when the stored abstract key it holds survives `Ratchet.evictOldest count`. -/
theorem KernelRefines.survives_iff
    {cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT}
    {origin : ratchet.RatchetChain} {send : Ratchet.SendState ratchet.RatchetChain}
    {receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial}
    {entry : ConcreteRatchetKernel} (h : KernelRefines cr origin send receive entry)
    (count j : ℕ) (p : ℕ × ratchet.RatchetMaterial) (hp : p ∈ receive.skipped)
    (hentry : (entry.refined.control.receive_cache.entries.val[j]!).val = p.1 + 1) :
    survivesEviction entry.refined.control.receive_cache count j = true ↔
      p ∈ Ratchet.evictOldest count receive.skipped := by
  rw [Ratchet.mem_evictOldest]
  simp only [survivesEviction, hentry, control_olderSequences_succ h.receiveControl, decide_eq_true_eq]
  exact ⟨fun hc => ⟨hp, hc⟩, fun hc => hc.2⟩

/-! ## The completed future transaction -/

/-- A completed future transaction retains exactly the cache that survives its admitted eviction and the newly derived skipped keys. The target skips at most 50 keys; the transaction evicts exactly the excess of the cached keys plus the skipped keys over the capacity of 50, computed from the entry control state by the production eviction; the committed cache begins with the surviving entries and continues with the skipped sequence numbers, staged from the first slot after the surviving keys. -/
structure FuturePendingRefines
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial) : Prop where
  entryRefines : KernelRefines cr origin send receive entry
  future : receive.n < target.val
  gapBound : target.val - receive.n - 1 ≤ 50
  evictedCount : pending.evicted.val =
    entry.refined.control.receive_cache.len.val + (target.val - receive.n - 1) - 50
  firstSlot : pending.first_slot.val = entry.refined.control.receive_cache.len.val - pending.evicted.val
  eviction : ∃ eviction : ReceiveEviction,
    EvictionRefines entry.refined.control pending.evicted eviction ∧ pending.first_slot = eviction.kept ∧
    ∀ i, i < eviction.kept.val →
      pending.committed_control.receive_cache.entries.val[i]! = eviction.state.receive_cache.entries.val[i]!
  skipped : pending.skipped.val = target.val - receive.n - 1
  committedSend : pending.committed_control.send_sequence = entry.refined.control.send_sequence
  committedReceive : pending.committed_control.receive_sequence = target
  committedLength : pending.committed_control.receive_cache.len.val =
    pending.first_slot.val + (target.val - receive.n - 1)
  cacheAppended : ∀ j, j < target.val - receive.n - 1 →
    (pending.committed_control.receive_cache.entries.val[pending.first_slot.val + j]!).val =
      receive.n + j + 1
  staging : FutureStagedRefines cr receive.ck receive.n pending.first_slot.val
    (target.val - receive.n - 1) pending.staged_slots
  finalChain : pending.final_receive_chain = Ratchet.chainAt cr receive.ck (target.val - receive.n)
  targetSequence : pending.target_sequence = target
  targetMaterial : pending.target_material = Ratchet.msgKeyAt cr receive.ck (target.val - receive.n - 1)

/-- The surviving keys and the skipped keys of a completed future transaction fit into the capacity of 50, and an evicting transaction fills it exactly. -/
theorem FuturePendingRefines.first_add_gap
    {cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT}
    {origin : ratchet.RatchetChain} {send : Ratchet.SendState ratchet.RatchetChain}
    {receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial}
    {entry : ConcreteRatchetKernel} {target : Std.U64}
    {pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial}
    (h : FuturePendingRefines cr origin send receive entry target pending) :
    pending.first_slot.val + (target.val - receive.n - 1) ≤ 50 ∧
      (0 < pending.evicted.val → pending.first_slot.val + (target.val - receive.n - 1) = 50) ∧
      (pending.evicted.val = 0 → pending.first_slot.val = entry.refined.control.receive_cache.len.val) ∧
      pending.evicted.val ≤ entry.refined.control.receive_cache.len.val := by
  have h1 := h.evictedCount
  have h2 := h.firstSlot
  have h3 := h.gapBound
  have h4 : entry.refined.control.receive_cache.len.val ≤ 50 := h.entryRefines.receiveControl.wf
  omega

/-- The open request carries the original entry/context and a fully refined future transaction. -/
def FutureOpenRefines
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (opened : ReceiveOpen Context) : Prop :=
  ∃ pending, opened.entry = entry ∧ opened.context = context ∧
    opened.prepared = ratchet.refined.PreparedReceive.PreparedReceiveFutureCase pending ∧
    FuturePendingRefines cr origin send receive entry target pending

/-- The authentication target is absent from the private skipped-key cache. -/
theorem FuturePendingRefines.target_absent
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : FuturePendingRefines cr origin send receive entry target pending) :
    lookup_receive_key pending.committed_control target = ok core.option.Option.None := by
  obtain ⟨hroom, -, -, hevle⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  obtain ⟨-, -, hsurv, -, -, -⟩ := hev.facts h.entryRefines.receiveControl hevle
  apply lookup_receive_key_of_not_mem _ _ (show pending.committed_control.Wf from by
    change pending.committed_control.receive_cache.len.val ≤ 50
    rw [h.committedLength]
    exact hroom)
  intro hmem
  obtain ⟨i, hi, heq⟩ := (mem_cacheSeqs_iff _ _).1 hmem
  by_cases hold : i < pending.first_slot.val
  · have hik : i < eviction.kept.val := by rw [← hfirst]; exact hold
    obtain ⟨hsrc, hentry, -⟩ := hsurv i hik
    obtain ⟨p, cached, hp, _, hkey, hsequence, _⟩ := h.entryRefines.slotSound _ hsrc
    have hpast := h.entryRefines.receiveControl.keys_lt p hp
    rw [hprefix i hik, hentry, ← hkey, hsequence] at heq
    have hfuture := h.future
    omega
  · have happended := h.cacheAppended (i - pending.first_slot.val) (by have hlen := h.committedLength; omega)
    rw [Nat.add_sub_of_le (by omega), heq] at happended
    have hlen := h.committedLength
    have hfuture := h.future
    omega

/-- Every transaction satisfying the semantic staging invariant passes production validation. -/
theorem FuturePendingRefines.valid
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : FuturePendingRefines cr origin send receive entry target pending) :
    ratchet.refined.pending_receive_is_valid entry.refined pending target = ok true := by
  obtain ⟨hroom, hfull, hzero, -⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  have hseq := h.entryRefines.receiveControl.seq
  have hwf : entry.refined.control.receive_cache.len.val ≤ 50 := h.entryRefines.receiveControl.wf
  have hskip := h.skipped
  refine ratchet.refined.pending_receive_is_valid_true entry.refined pending target eviction
    h.targetSequence (by simpa only [hseq] using h.future) hev.evict hfirst hev.length
    h.committedSend h.committedReceive (by rw [hseq]; exact hskip)
    (by rw [hskip]; exact hroom) (fun hpos => by rw [hskip]; exact hfull hpos) hwf
    (fun _ i hi => by
      obtain ⟨p, cached, _, hcached, hkey, _, _⟩ := h.entryRefines.slotSound i hi
      exact ⟨cached, hcached, hkey⟩)
    (by rw [hskip]; exact h.committedLength)
    (h.target_absent cr origin send receive entry target pending)
    (fun i hi => hprefix i (by rw [← hfirst]; exact hi))
    h.entryRefines.slotsAboveLenEmpty
    (fun hlt => h.entryRefines.slotsAboveLenEmpty _ (by
      by_cases hE : pending.evicted.val = 0
      · have := hzero hE
        omega
      · have := hfull (by omega)
        omega) hlt)
    (fun i hi hj => h.staging.empty i hi (Or.inr (by rw [hskip] at hj; exact hj))) ?_
  intro j hj
  obtain ⟨cached, hcached, hsequence, _⟩ := h.staging.staged j (by rw [hskip] at hj; exact hj)
  refine ⟨cached, hcached, by rw [hseq]; exact hsequence, UScalar.eq_of_val_eq ?_⟩
  rw [hsequence]
  exact h.cacheAppended j (by rw [hskip] at hj; exact hj)

end beaconcrypt_core.ratchet.concrete

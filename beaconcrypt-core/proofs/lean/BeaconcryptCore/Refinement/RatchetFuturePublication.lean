import BeaconcryptCore.Refinement.RatchetFutureFinalization

/-! Exact future publication preserves canonical chains and counters, and the full skipped-material correspondence with the ideal poststate, which evicts the excess oldest stored keys. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core.ratchet.control

set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace beaconcrypt_core.ratchet.refined

/-- A non-evicting future publication copies only the staged window and installs the validated control and chain. -/
theorem publish_future_receive_exact {SendChain ReceiveChain Material : Type}
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material)
    (hbound : pending.first_slot.val + pending.skipped.val ≤ 50)
    (hzero : pending.evicted.val = 0) :
    ∃ published, publish_future_receive state pending = ok published ∧
      published.control = pending.committed_control ∧ published.send_chain = state.send_chain ∧
      published.receive_chain = pending.final_receive_chain ∧
      ∀ i, i < 50 → published.receive_slots.val[i]! =
        if pending.first_slot.val ≤ i ∧ i < pending.first_slot.val + pending.skipped.val
        then pending.staged_slots.val[i]! else state.receive_slots.val[i]! := by
  obtain ⟨out, remaining, hrun, _, hsend, _, hslots, _⟩ :=
    publish_future_receive_slots_exact state pending.staged_slots pending.first_slot pending.skipped hbound
  obtain ⟨available, havailable, havailableval⟩ := uscalar_sub_eq_ok (UScalar.cast UScalarTy.Usize 50#u64)
    (UScalar.cast UScalarTy.Usize pending.first_slot) (by scalar_tac)
  refine ⟨{ out with control := pending.committed_control, receive_chain := pending.final_receive_chain }, ?_, rfl, hsend, rfl, hslots⟩
  simp only [publish_future_receive, lift, capacity_eq_ok, bind_tc_ok,
    ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize pending.first_slot > UScalar.cast UScalarTy.Usize 50#u64),
    havailable, ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize pending.skipped > available),
    ite_eq_right (by scalar_tac : ¬pending.evicted > 0#u8), hrun]
  rfl

/-- An evicting future publication recomputes the eviction from the live control state, compacts the surviving live material into the leading slots in the order of the eviction's sources (dropping the evicted material), copies the staged window after it, and installs the validated control and chain. -/
theorem publish_future_receive_evicting_exact {SendChain ReceiveChain Material : Type}
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material) (eviction : ReceiveEviction)
    (hbound : pending.first_slot.val + pending.skipped.val ≤ 50)
    (hpos : 0 < pending.evicted.val)
    (hevict : evict_oldest_receive_keys state.control pending.evicted =
      ok (core.option.Option.Some eviction))
    (hfirst : pending.first_slot = eviction.kept)
    (hsrc : ∀ k, k < eviction.kept.val → (eviction.sources.val[k]!).val < 50)
    (hinj : ∀ k k', k < eviction.kept.val → k' < eviction.kept.val →
      (eviction.sources.val[k]!).val = (eviction.sources.val[k']!).val → k = k') :
    ∃ published, publish_future_receive state pending = ok published ∧
      published.control = pending.committed_control ∧ published.send_chain = state.send_chain ∧
      published.receive_chain = pending.final_receive_chain ∧
      ∀ i, i < 50 → published.receive_slots.val[i]! =
        if pending.first_slot.val ≤ i ∧ i < pending.first_slot.val + pending.skipped.val
        then pending.staged_slots.val[i]!
        else if i < pending.first_slot.val
          then state.receive_slots.val[(eviction.sources.val[i]!).val]! else core.option.Option.None := by
  obtain ⟨compacted, hcompact, _, hcsend, _, hcslots⟩ :=
    compact_receive_slots_exact state eviction.sources eviction.kept (by rw [← hfirst]; omega) hsrc hinj
  obtain ⟨out, remaining, hrun, _, hsend, _, hslots, _⟩ :=
    publish_future_receive_slots_exact compacted pending.staged_slots pending.first_slot pending.skipped hbound
  obtain ⟨available, havailable, havailableval⟩ := uscalar_sub_eq_ok (UScalar.cast UScalarTy.Usize 50#u64)
    (UScalar.cast UScalarTy.Usize pending.first_slot) (by scalar_tac)
  refine ⟨{ out with control := pending.committed_control, receive_chain := pending.final_receive_chain },
    ?_, rfl, hsend.trans hcsend, rfl, ?_⟩
  · simp only [publish_future_receive, lift, capacity_eq_ok, bind_tc_ok,
      ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize pending.first_slot > UScalar.cast UScalarTy.Usize 50#u64),
      havailable, ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize pending.skipped > available),
      ite_eq_left (by scalar_tac : pending.evicted > 0#u8), hevict, ite_eq_left hfirst.symm, hcompact,
      hrun]
    rfl
  · intro i hi
    show out.receive_slots.val[i]! = _
    rw [hslots i hi, hcslots i hi, ← hfirst]

/-- **Future publication with its eviction.**  On a live state with at most 50 cached entries, pairwise distinct cached sequence numbers and empty slots beyond the cache, a future publication whose first staging slot is the number of keys kept by the eviction it names copies the staged window, moves each surviving live material to its compacted slot below the window, and leaves every slot beyond the window empty; it installs the validated control and chain. -/
theorem publish_future_receive_eviction_exact {SendChain ReceiveChain Material : Type}
    (state : RefinedRatchet SendChain ReceiveChain Material)
    (pending : PendingReceive ReceiveChain Material) (eviction : ReceiveEviction)
    (hwf : state.control.Wf) (hnodup : (liveSequences state.control.receive_cache).Nodup)
    (hevict : evict_oldest_receive_keys state.control pending.evicted =
      ok (core.option.Option.Some eviction))
    (hfirst : pending.first_slot = eviction.kept)
    (hcount : pending.evicted.val ≤ state.control.receive_cache.len.val)
    (hbound : pending.first_slot.val + pending.skipped.val ≤ 50)
    (habove : ∀ i, state.control.receive_cache.len.val ≤ i → i < 50 →
      state.receive_slots.val[i]! = core.option.Option.None) :
    ∃ published, publish_future_receive state pending = ok published ∧
      published.control = pending.committed_control ∧ published.send_chain = state.send_chain ∧
      published.receive_chain = pending.final_receive_chain ∧
      ∀ i, i < 50 → published.receive_slots.val[i]! =
        if pending.first_slot.val ≤ i ∧ i < pending.first_slot.val + pending.skipped.val
        then pending.staged_slots.val[i]!
        else if i < pending.first_slot.val
          then state.receive_slots.val[(eviction.sources.val[i]!).val]! else core.option.Option.None := by
  obtain ⟨hkept, -, hsurv, hinj, -, hident⟩ :=
    beaconcrypt_core.ratchet.concrete.evict_oldest_receive_keys_facts hwf hnodup hevict hcount
  have hfirstv : pending.first_slot.val = eviction.kept.val := by rw [hfirst]
  by_cases hz : pending.evicted.val = 0
  · obtain ⟨published, hpublish, hcontrol, hsend, hreceive, hslots⟩ :=
      publish_future_receive_exact state pending hbound hz
    refine ⟨published, hpublish, hcontrol, hsend, hreceive, fun i hi => ?_⟩
    rw [hslots i hi]
    by_cases hwin : pending.first_slot.val ≤ i ∧ i < pending.first_slot.val + pending.skipped.val
    · rw [ite_eq_left hwin, ite_eq_left hwin]
    · rw [ite_eq_right hwin, ite_eq_right hwin]
      by_cases hlo : i < pending.first_slot.val
      · rw [ite_eq_left hlo, hident hz i (by omega)]
      · rw [ite_eq_right hlo]
        exact habove i (by omega) hi
  · exact publish_future_receive_evicting_exact state pending eviction hbound (by omega) hevict hfirst
      (fun k hk => by have := (hsurv k hk).1; have : state.control.receive_cache.len.val ≤ 50 := hwf; omega)
      hinj

end beaconcrypt_core.ratchet.refined

namespace beaconcrypt_core.ratchet.concrete

variable {AD PT CT : Type}

/-- The ideal poststate represented by a successfully authenticated future transaction: the chain advances to the target, the excess oldest stored keys are evicted (`Ratchet.evictOldest` with `Ratchet.evictCount`), and the skipped keys are stored, exactly as `Ratchet.recvStep` does. -/
def futureReceiveState
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial) (target : Std.U64) :
    Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial :=
  { ck := Ratchet.chainAt cr receive.ck (target.val - receive.n), n := target.val,
    skipped := Ratchet.evictOldest (Ratchet.evictCount receive.skipped.length (target.val - receive.n - 1))
        receive.skipped ++ Ratchet.skipKeys cr receive.ck receive.n (target.val - receive.n - 1) }

/-- The eviction count of a completed future transaction is the ideal model's eviction count. -/
theorem FuturePendingRefines.evictCount_eq
    {cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT}
    {origin : ratchet.RatchetChain} {send : Ratchet.SendState ratchet.RatchetChain}
    {receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial}
    {entry : ConcreteRatchetKernel} {target : Std.U64}
    {pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial}
    (h : FuturePendingRefines cr origin send receive entry target pending) :
    Ratchet.evictCount receive.skipped.length (target.val - receive.n - 1) = pending.evicted.val := by
  have hlen := h.entryRefines.receiveControl.cache.length_eq
  rw [cacheSeqs_length, List.length_map] at hlen
  rw [h.evictedCount, Ratchet.evictCount, Ratchet.maxSkip, ← hlen]

/-- The completed private control cache is, in slot order, the cached sequence numbers that survive the eviction followed by exactly the skipped sequences. -/
theorem FuturePendingRefines.cache_sequences
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : FuturePendingRefines cr origin send receive entry target pending) :
    cacheSeqs pending.committed_control.receive_cache =
      keepNewerSequences pending.evicted.val (cacheSeqs entry.refined.control.receive_cache) ++
        (List.range (target.val - receive.n - 1)).map (fun j => receive.n + j + 1) := by
  obtain ⟨-, -, -, hevle⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  obtain ⟨-, hlive, -, -, -, -⟩ := hev.facts h.entryRefines.receiveControl hevle
  rw [cacheSeqs_eq_liveSequences entry.refined.control.receive_cache, ← hlive,
    ← cacheSeqs_eq_liveSequences]
  simp only [cacheSeqs, h.committedLength, List.range_add, List.map_append, List.map_map]
  congr 1
  · rw [hev.length, ← hfirst]
    apply List.map_congr_left
    intro i hi
    rw [hprefix i (by rw [← hfirst]; exact List.mem_range.mp hi)]
  · apply List.map_congr_left
    intro j hj
    exact h.cacheAppended j (List.mem_range.mp hj)

/-- Completed private control represents the ideal future poststate, including its eviction, before any material is published. -/
theorem FuturePendingRefines.control_refines
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : FuturePendingRefines cr origin send receive entry target pending) :
    Refines cr origin (futureReceiveState cr receive target) pending.committed_control := by
  have hsk : Ratchet.skipKeys cr receive.ck receive.n (target.val - receive.n - 1) =
      (List.range (target.val - receive.n - 1)).map
        (fun j => (receive.n + j, Ratchet.msgKeyAt cr origin (receive.n + j))) := by
    rw [h.entryRefines.receiveControl.chain]
    exact Ratchet.skipKeys_eq_map_range cr origin receive.n _
  have hE := h.evictCount_eq
  have hsub := Ratchet.evictOldest_sublist
    (Ratchet.evictCount receive.skipped.length (target.val - receive.n - 1)) receive.skipped
  obtain ⟨hroom, -, -, -⟩ := h.first_add_gap
  refine ⟨?_, ?_, target.hmax, ?_, ?_, ?_, ?_, ?_⟩
  · change pending.committed_control.receive_cache.len.val ≤ 50
    rw [h.committedLength]
    exact hroom
  · exact congrArg UScalar.val h.committedReceive
  · change Ratchet.chainAt cr receive.ck (target.val - receive.n) = Ratchet.chainAt cr origin target.val
    rw [h.entryRefines.receiveControl.chain, Ratchet.chainAt_chainAt, Nat.add_sub_of_le (by have hf := h.future; omega)]
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.entryRefines.receiveControl.keys p (hsub.subset hp)
    · rw [hsk] at hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      rfl
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Nat.lt_trans (h.entryRefines.receiveControl.keys_lt p (hsub.subset hp)) h.future
    · have := Ratchet.mem_skipKeys_index cr receive.ck receive.n (target.val - receive.n - 1) hp
      have := h.future
      change p.1 < target.val
      omega
  · change ((Ratchet.evictOldest (Ratchet.evictCount receive.skipped.length (target.val - receive.n - 1))
        receive.skipped ++ Ratchet.skipKeys cr receive.ck receive.n (target.val - receive.n - 1)).map Prod.fst).Nodup
    rw [List.map_append]
    refine List.Nodup.append (h.entryRefines.receiveControl.nodup.sublist (hsub.map _))
      (Ratchet.nodup_skipKeys _ _ _ _) ?_
    intro i hi hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hj
    have := h.entryRefines.receiveControl.keys_lt p (hsub.subset hp)
    have := Ratchet.mem_skipKeys_index cr receive.ck receive.n (target.val - receive.n - 1) hq
    omega
  · change (cacheSeqs pending.committed_control.receive_cache).Perm
      ((Ratchet.evictOldest (Ratchet.evictCount receive.skipped.length (target.val - receive.n - 1))
        receive.skipped ++ Ratchet.skipKeys cr receive.ck receive.n (target.val - receive.n - 1)).map
          (fun p => p.1 + 1))
    rw [h.cache_sequences cr origin send receive entry target pending, List.map_append, hsk, List.map_map, hE]
    exact List.Perm.append
      (keepNewerSequences_perm_evictOldest _ _ _ h.entryRefines.receiveControl.cache) (List.Perm.refl _)

/-- Publishing a canonical future transaction establishes the entire kernel relation, against the ideal poststate with its eviction, without a poststate assumption. The surviving live material moves with its keys, the evicted material leaves the live slots, and the staged skipped material is installed after the survivors. -/
theorem FuturePendingRefines.publication
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : FuturePendingRefines cr origin send receive entry target pending) :
    ∃ published, ratchet.refined.publish_future_receive entry.refined pending = ok published ∧
      KernelRefines cr origin send (futureReceiveState cr receive target) { refined := published } := by
  obtain ⟨hroom, hfull, hzero, hevle⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  obtain ⟨hkept, -, hsurv, hinj, hcomplete, hident⟩ := hev.facts h.entryRefines.receiveControl hevle
  have hlen50 : entry.refined.control.receive_cache.len.val ≤ 50 := h.entryRefines.receiveControl.wf
  have hfirstv : pending.first_slot.val = eviction.kept.val := by rw [hfirst]
  have hskip := h.skipped
  set gap := target.val - receive.n - 1 with hgapdef
  have hE := h.evictCount_eq
  obtain ⟨published, hpublish, hcontrol, hsend, hreceive, hslots⟩ : ∃ published,
      ratchet.refined.publish_future_receive entry.refined pending = ok published ∧
      published.control = pending.committed_control ∧ published.send_chain = entry.refined.send_chain ∧
      published.receive_chain = pending.final_receive_chain ∧
      ∀ i, i < 50 → published.receive_slots.val[i]! =
        if pending.first_slot.val ≤ i ∧ i < pending.first_slot.val + gap
        then pending.staged_slots.val[i]!
        else if i < pending.first_slot.val
          then entry.refined.receive_slots.val[(eviction.sources.val[i]!).val]!
          else core.option.Option.None := by
    by_cases hz : pending.evicted.val = 0
    · obtain ⟨published, hpublish, hcontrol, hsend, hreceive, hslots⟩ :=
        ratchet.refined.publish_future_receive_exact entry.refined pending (by omega) hz
      refine ⟨published, hpublish, hcontrol, hsend, hreceive, fun i hi => ?_⟩
      rw [hslots i hi, hskip]
      by_cases hwin : pending.first_slot.val ≤ i ∧ i < pending.first_slot.val + gap
      · rw [ite_eq_left hwin, ite_eq_left hwin]
      · rw [ite_eq_right hwin, ite_eq_right hwin]
        by_cases hlo : i < pending.first_slot.val
        · rw [ite_eq_left hlo, hident hz i (by omega)]
        · rw [ite_eq_right hlo]
          exact h.entryRefines.slotsAboveLenEmpty i (by have := hzero hz; omega) hi
    · obtain ⟨published, hpublish, hcontrol, hsend, hreceive, hslots⟩ :=
        ratchet.refined.publish_future_receive_evicting_exact entry.refined pending eviction (by omega)
          (by omega) hev.evict hfirst
          (fun k hk => by have := (hsurv k hk).1; omega) hinj
      refine ⟨published, hpublish, hcontrol, hsend, hreceive, fun i hi => ?_⟩
      rw [hslots i hi, hskip]
  have hsk : Ratchet.skipKeys cr receive.ck receive.n gap =
      (List.range gap).map
        (fun j => (receive.n + j, Ratchet.msgKeyAt cr origin (receive.n + j))) := by
    rw [h.entryRefines.receiveControl.chain]
    exact Ratchet.skipKeys_eq_map_range cr origin receive.n _
  have hmaterial : ∀ j, Ratchet.msgKeyAt cr receive.ck j = Ratchet.msgKeyAt cr origin (receive.n + j) := by
    intro j
    rw [h.entryRefines.receiveControl.chain, Ratchet.msgKeyAt_chainAt]
  refine ⟨published, hpublish, {
    receiveControl := by simpa only [hcontrol] using h.control_refines cr origin send receive entry target pending,
    sendSequence := by simpa only [hcontrol, h.committedSend] using h.entryRefines.sendSequence,
    sendLt := h.entryRefines.sendLt,
    sendChain := hsend.trans h.entryRefines.sendChain,
    receiveChain := hreceive.trans h.finalChain,
    slotSound := ?_, slotComplete := ?_, slotsAboveLenEmpty := ?_
  }⟩
  · intro i hi
    have hlen : i < pending.first_slot.val + gap := by
      simpa only [hcontrol, h.committedLength] using hi
    have hib : i < 50 := by omega
    by_cases hold : i < pending.first_slot.val
    · have hik : i < eviction.kept.val := by omega
      obtain ⟨hsrc, hentry, hsurvive⟩ := hsurv i hik
      obtain ⟨p, cached, hp, hcached, hsequence, hvalue, hmat⟩ := h.entryRefines.slotSound _ hsrc
      have hpe : p ∈ Ratchet.evictOldest (Ratchet.evictCount receive.skipped.length gap) receive.skipped := by
        rw [hE]
        exact (h.entryRefines.survives_iff _ _ p hp (by rw [← hsequence]; exact hvalue)).1 hsurvive
      refine ⟨p, cached, List.mem_append_left _ hpe, ?_, ?_, hvalue, hmat⟩
      · rw [hslots i hib, ite_eq_right (by omega), ite_eq_left hold]
        exact hcached
      · rw [hcontrol, hprefix i hik, hentry]
        exact hsequence
    · let j := i - pending.first_slot.val
      have hj : j < gap := by dsimp only [j]; omega
      have hij : pending.first_slot.val + j = i := by dsimp only [j]; omega
      obtain ⟨cached, hcached, hsequence, hmat⟩ := h.staging.staged j hj
      refine ⟨(receive.n + j, Ratchet.msgKeyAt cr origin (receive.n + j)), cached, ?_, ?_, ?_, hsequence, hmat.trans (hmaterial j)⟩
      · apply List.mem_append_right
        rw [hsk]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      · rw [hslots i hib, ite_eq_left (by omega), ← hij]
        exact hcached
      · apply UScalar.eq_of_val_eq
        simpa only [hcontrol, ← hij, hsequence] using (h.cacheAppended j hj).symm
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have hpe := hp
      rw [hE] at hpe
      have hpold := (Ratchet.mem_evictOldest.mp hpe).1
      obtain ⟨k, hk, cached, hcached, hsequence, hvalue, hmat⟩ := h.entryRefines.slotComplete p hpold
      have hsurvive := (h.entryRefines.survives_iff _ k p hpold (by rw [← hsequence]; exact hvalue)).2 hpe
      obtain ⟨i, hik, hsi⟩ := hcomplete k hk hsurvive
      obtain ⟨-, hentry, -⟩ := hsurv i hik
      refine ⟨i, ?_, cached, ?_, ?_, hvalue, hmat⟩
      · simp only [hcontrol, h.committedLength]
        omega
      · rw [hslots i (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hsi]
        exact hcached
      · rw [hcontrol, hprefix i hik, hentry, hsi]
        exact hsequence
    · rw [hsk] at hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj' := List.mem_range.mp hj
      obtain ⟨cached, hcached, hsequence, hmat⟩ := h.staging.staged j hj'
      refine ⟨pending.first_slot.val + j, ?_, cached, ?_, ?_, hsequence, hmat.trans (hmaterial j)⟩
      · simp only [hcontrol, h.committedLength]
        omega
      · rw [hslots _ (by omega), ite_eq_left (by omega)]
        exact hcached
      · apply UScalar.eq_of_val_eq
        simpa only [hcontrol, hsequence] using (h.cacheAppended j hj').symm
  · intro i hlo hi
    have hlen : pending.first_slot.val + gap ≤ i := by
      simpa only [hcontrol, h.committedLength] using hlo
    rw [hslots i hi, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Any accepted callback result publishes the canonical future poststate. -/
theorem FutureOpenRefines.finish_some {Context Plaintext : Type}
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (opened : ReceiveOpen Context)
    (h : FutureOpenRefines cr origin send receive entry context target opened)
    (plaintext : Plaintext) :
    ∃ published, opened.finish (core.option.Option.Some plaintext) =
        ok ({ refined := published }, core.option.Option.Some plaintext) ∧
      KernelRefines cr origin send (futureReceiveState cr receive target) { refined := published } := by
  obtain ⟨pending, hentry, _, hphase, hpending⟩ := h
  obtain ⟨published, hpublish, hkernel⟩ := hpending.publication cr origin send receive entry target pending
  refine ⟨published, ?_, hkernel⟩
  simp only [ReceiveOpen.finish, hphase, hentry, hpublish, bind_tc_ok]

/-- Authentication receives exactly the ideal target material. -/
theorem FutureOpenRefines.material_exact {Context : Type}
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (opened : ReceiveOpen Context)
    (h : FutureOpenRefines cr origin send receive entry context target opened) :
    opened.material = ok (core.option.Option.Some (Ratchet.msgKeyAt cr receive.ck (target.val - receive.n - 1))) := by
  obtain ⟨pending, _, _, hphase, hpending⟩ := h
  simp only [ReceiveOpen.material, hphase, hpending.targetMaterial]

/-- Successful ideal authentication agrees with the actual future publication and preserves every kernel invariant. -/
theorem FutureOpenRefines.finish_success_refines {Context : Type}
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (opened : ReceiveOpen Context)
    (h : FutureOpenRefines cr origin send receive entry context target opened)
    (ad : AD) (ciphertext : CT) (plaintext : PT)
    (hdecrypt : cr.dec (Ratchet.msgKeyAt cr receive.ck (target.val - receive.n - 1)) ad ciphertext = some plaintext) :
    ∃ published, opened.finish (core.option.Option.Some plaintext) =
        ok ({ refined := published }, core.option.Option.Some plaintext) ∧
      Ratchet.recvStep cr receive ad ⟨target.val - 1, ciphertext⟩ =
        (.ok plaintext, futureReceiveState cr receive target) ∧
      KernelRefines cr origin send (futureReceiveState cr receive target) { refined := published } := by
  obtain ⟨published, hfinish, hkernel⟩ := h.finish_some cr origin send receive entry context target opened plaintext
  obtain ⟨pending, _, _, _, hpending⟩ := h
  have hf := hpending.future
  have hge : receive.n ≤ target.val - 1 := by omega
  have hgap : target.val - 1 - receive.n = target.val - receive.n - 1 := by omega
  have hlen := hpending.entryRefines.receiveControl.cache.length_eq
  simp only [cacheSeqs_length, List.length_map] at hlen
  have hideal := Ratchet.recvStep_chain_ok cr receive ad ⟨target.val - 1, ciphertext⟩ plaintext
    (Ratchet.lookup_eq_none_of_keys_lt hpending.entryRefines.receiveControl.keys_lt hge) hge
    (by have hc := hpending.gapBound; simp only [Ratchet.maxSkip]; omega)
    (by simpa only [hgap] using hdecrypt)
  refine ⟨published, hfinish, ?_, hkernel⟩
  simpa only [hgap, show target.val - receive.n - 1 + 1 = target.val - receive.n by omega,
    show target.val - 1 + 1 = target.val by omega, futureReceiveState] using hideal

end beaconcrypt_core.ratchet.concrete

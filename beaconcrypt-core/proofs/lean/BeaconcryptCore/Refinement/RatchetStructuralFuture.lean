import BeaconcryptCore.Refinement.RatchetStructural
import BeaconcryptCore.Refinement.RatchetFuturePublication

/-! Future publication preserves structural validity for arbitrary chains and materials. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace beaconcrypt_core.ratchet.control

/-- Appending an exact interval of fresh sequence numbers preserves structural control validity. -/
theorem ValidControl.extend {entry committed : RatchetState} (h : ValidControl entry)
    (count : Nat) (hcapacity : committed.Wf)
    (hreceive : entry.receive_sequence.val + count ≤ committed.receive_sequence.val)
    (hcache : cacheSeqs committed.receive_cache = cacheSeqs entry.receive_cache ++
      (List.range count).map (fun j => entry.receive_sequence.val + j + 1)) :
    ValidControl committed := by
  refine ⟨hcapacity, ?_, ?_, ?_⟩
  · intro sequence hmem
    rw [hcache] at hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.positive sequence hmem
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      omega
  · intro sequence hmem
    rw [hcache] at hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · have := h.past sequence hmem
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
      have := List.mem_range.mp hj
      omega
  · rw [hcache]
    refine List.Nodup.append h.unique (List.nodup_range.map (by intro i j heq; dsimp at heq; omega)) ?_
    intro sequence hmem hnew
    obtain ⟨j, _, heq⟩ := List.mem_map.mp hnew
    have := h.past sequence hmem
    omega

/-- Keeping a sublist of the cached sequence numbers and appending an exact interval of fresh sequence numbers preserves structural control validity. This covers a future receive that first evicts cached keys. -/
theorem ValidControl.extend_sublist {entry committed : RatchetState} (h : ValidControl entry)
    (kept : List ℕ) (hsub : kept.Sublist (cacheSeqs entry.receive_cache))
    (count : Nat) (hcapacity : committed.Wf)
    (hreceive : entry.receive_sequence.val + count ≤ committed.receive_sequence.val)
    (hcache : cacheSeqs committed.receive_cache = kept ++
      (List.range count).map (fun j => entry.receive_sequence.val + j + 1)) :
    ValidControl committed := by
  refine ⟨hcapacity, ?_, ?_, ?_⟩
  · intro sequence hmem
    rw [hcache] at hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.positive sequence (hsub.subset hmem)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      omega
  · intro sequence hmem
    rw [hcache] at hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · have := h.past sequence (hsub.subset hmem)
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
      have := List.mem_range.mp hj
      omega
  · rw [hcache]
    refine List.Nodup.append (h.unique.sublist hsub)
      (List.nodup_range.map (by intro i j heq; dsimp at heq; omega)) ?_
    intro sequence hmem hnew
    obtain ⟨j, _, heq⟩ := List.mem_map.mp hnew
    have := h.past sequence (hsub.subset hmem)
    omega

end beaconcrypt_core.ratchet.control

namespace beaconcrypt_core.ratchet.refined

open ratchet.control

/-- Exact validated transaction shape suffices for structural publication; no material derivation premise is needed. The transaction names the eviction it was admitted with, stages from the number of kept keys, keeps the surviving entries as its committed prefix, and stages a key tagged with each appended committed sequence. -/
theorem ValidRefined.future_publication {SendChain ReceiveChain Material : Type}
    (state : RefinedRatchet SendChain ReceiveChain Material) (h : ValidRefined state)
    (pending : PendingReceive ReceiveChain Material) (eviction : ReceiveEviction)
    (hcontrol : ValidControl pending.committed_control)
    (hevict : evict_oldest_receive_keys state.control pending.evicted =
      ok (core.option.Option.Some eviction))
    (hcount : pending.evicted.val ≤ state.control.receive_cache.len.val)
    (hfirst : pending.first_slot = eviction.kept)
    (hlength : pending.committed_control.receive_cache.len.val = pending.first_slot.val + pending.skipped.val)
    (hprefix : ∀ i, i < eviction.kept.val →
      pending.committed_control.receive_cache.entries.val[i]! = eviction.state.receive_cache.entries.val[i]!)
    (hstaged : ∀ j, j < pending.skipped.val → ∃ cached,
      pending.staged_slots.val[pending.first_slot.val + j]! = core.option.Option.Some cached ∧
      cached.sequence = pending.committed_control.receive_cache.entries.val[pending.first_slot.val + j]!) :
    ∃ published, publish_future_receive state pending = ok published ∧ ValidRefined published := by
  have hcapacity : pending.first_slot.val + pending.skipped.val ≤ 50 := by
    have hc := hcontrol.capacity
    change pending.committed_control.receive_cache.len.val ≤ 50 at hc
    omega
  have hwf : state.control.Wf := h.control.capacity
  have hlen50 : state.control.receive_cache.len.val ≤ 50 := hwf
  have hnodup : (liveSequences state.control.receive_cache).Nodup := h.control.unique
  obtain ⟨-, -, hsurv, -, -, -⟩ :=
    beaconcrypt_core.ratchet.concrete.evict_oldest_receive_keys_facts hwf hnodup hevict hcount
  have hfirstv : pending.first_slot.val = eviction.kept.val := by rw [hfirst]
  obtain ⟨published, hpublish, hpublishedControl, _, _, hslots⟩ :=
    publish_future_receive_eviction_exact state pending eviction hwf hnodup hevict hfirst hcount
      hcapacity (fun i hlo hi => h.slots.empty i hlo hi)
  refine ⟨published, hpublish, ⟨by simpa only [hpublishedControl] using hcontrol, ?_⟩⟩
  intro i hi
  by_cases hold : i < pending.first_slot.val
  · have hik : i < eviction.kept.val := by omega
    obtain ⟨hsrc, hentry, -⟩ := hsurv i hik
    obtain ⟨cached, hcached, hsequence⟩ := h.slots.live h.control.capacity _ hsrc
    have hout : published.receive_slots.val[i]! = core.option.Option.Some cached := by
      rw [hslots i hi, ite_eq_right (by omega), ite_eq_left hold]
      exact hcached
    simp only [hout, hpublishedControl]
    exact ⟨by rw [hlength]; omega, by rw [hprefix i hik, hentry]; exact hsequence⟩
  · by_cases hlive : i < pending.committed_control.receive_cache.len.val
    · let j := i - pending.first_slot.val
      have hj : j < pending.skipped.val := by dsimp only [j]; omega
      have hij : pending.first_slot.val + j = i := by dsimp only [j]; omega
      obtain ⟨cached, hcached, hsequence⟩ := hstaged j hj
      have hout : published.receive_slots.val[i]! = core.option.Option.Some cached := by
        rw [hslots i hi, ite_eq_left (by omega), ← hij]
        exact hcached
      simp only [hout, hpublishedControl]
      exact ⟨hlive, by simpa only [hij] using hsequence⟩
    · have hout : published.receive_slots.val[i]! = core.option.Option.None := by
        rw [hslots i hi, ite_eq_right (by omega), ite_eq_right hold]
      simp only [hout, hpublishedControl]
      omega

end beaconcrypt_core.ratchet.refined

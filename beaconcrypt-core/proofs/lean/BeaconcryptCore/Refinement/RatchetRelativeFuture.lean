import BeaconcryptCore.Refinement.RatchetStructuralFuture
import BeaconcryptCore.Refinement.RatchetExecution

/-!
# Relative future derivation from structurally valid entries

Future receive preparation needs structural cache validity, but does not require old cached material or the entry chain to have canonical provenance from a session origin. This invariant retains the exact new chain and message-material derivation relative to the supplied entry receive chain. A future receive whose cached and skipped keys together exceed the capacity of 50 evicts exactly the excess oldest cached keys; the surviving keys move to the leading slots and the skipped keys are staged after them.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core.ratchet.control

set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace beaconcrypt_core.ratchet.concrete

variable {AD PT CT Context : Type}

/-- A live KDF continuation owns a private prefix of the admitted future derivations. The target skips at most 50 keys; the continuation evicts exactly the excess of the cached keys plus the skipped keys over the capacity of 50, computed from the entry control state by the production eviction, and stages its derivations from the first slot after the surviving keys. -/
structure RelativeFutureKdf
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64) (count : Nat)
    (pending : ReceiveKdf Context) : Prop where
  entryValid : ratchet.refined.ValidRefined entry.refined
  entryEq : pending.entry = entry
  contextEq : pending.context = context
  targetEq : pending.target = target
  future : entry.refined.control.receive_sequence.val < target.val
  gapBound : target.val - entry.refined.control.receive_sequence.val - 1 ≤ 50
  position : count < target.val - entry.refined.control.receive_sequence.val
  evictedCount : pending.evicted.val = entry.refined.control.receive_cache.len.val +
    (target.val - entry.refined.control.receive_sequence.val - 1) - 50
  firstSlot : pending.first_slot.val = entry.refined.control.receive_cache.len.val - pending.evicted.val
  eviction : ∃ eviction : ReceiveEviction,
    EvictionRefines entry.refined.control pending.evicted eviction ∧ pending.first_slot = eviction.kept ∧
    FutureControlRefines eviction.state count pending.working_control
  skipped : pending.skipped.val = count
  remaining : pending.remaining.val = target.val - entry.refined.control.receive_sequence.val - count
  staging : FutureStagedRefines cr entry.refined.receive_chain entry.refined.control.receive_sequence.val
    pending.first_slot.val count pending.staged_slots
  requestInput : pending.request.input = (Ratchet.chainAt cr entry.refined.receive_chain count).bytes
  requestInfo : pending.request.info = ratchet.SYM_RATCHET_INFO

/-- A non-final KDF response advances the private staging transaction by exactly one derivation. -/
theorem RelativeFutureKdf.resume_more
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64) (count : Nat)
    (pending : ReceiveKdf Context)
    (h : RelativeFutureKdf cr entry context target count pending)
    (hmore : 1 < pending.remaining.val) (response : ratchet.RatchetKdfResponse)
    (hresponse : ResponseRefines cr (Ratchet.chainAt cr entry.refined.receive_chain count) response) :
    ∃ next,
      pending.resume response = ok (ReceiveEffect.ReceiveKdfRequested next) ∧
      RelativeFutureKdf cr entry context target (count + 1) next := by
  have hlen50 : entry.refined.control.receive_cache.len.val ≤ 50 := h.entryValid.control.capacity
  rcases h with ⟨hentry, hentryEq, hcontext, htarget, hfuture, hgap, hpos, hevicted, hfirstval, heviction, hskipped, hremaining, hstaging, hinput, hinfo⟩
  obtain ⟨eviction, hevictionRefines, hfirst, hcontrol⟩ := heviction
  have hfirstlen : pending.first_slot.val = eviction.state.receive_cache.len.val := by
    rw [hfirst, hevictionRefines.length]
  have hevrsv : eviction.state.receive_sequence.val = entry.refined.control.receive_sequence.val := by
    rw [hevictionRefines.receiveSequence]
  obtain ⟨hsend, hsequence, hlen, hprefix, happended⟩ := hcontrol
  obtain ⟨advanced, hadvanced, hadvancedSequence, hadvancedSlot, hadvancedControl⟩ :=
    FutureControlRefines.advance eviction.state pending.working_control count
      ⟨hsend, hsequence, hlen, hprefix, happended⟩ (by scalar_tac) (by omega)
  obtain ⟨hadvsend, hadvsequence, hadvlen, hadvprefix, hadvappended⟩ := hadvancedControl
  have hlast := hadvappended count (by omega)
  have hkey : advanced.state.receive_cache.entries.val[pending.working_control.receive_cache.len.val]! = advanced.state.receive_sequence :=
    UScalar.eq_of_val_eq (by simpa only [hlen, hadvsequence, Nat.add_assoc] using hlast)
  have hget := receive_key_at_some advanced.state pending.working_control.receive_cache.len advanced.state.receive_sequence (by omega) (by omega) hkey
  have hempty : pending.staged_slots.val[(UScalar.cast UScalarTy.Usize pending.working_control.receive_cache.len).val]! = core.option.Option.None :=
    hstaging.empty _ (by scalar_tac) (Or.inr (by scalar_tac))
  have hindex : pending.staged_slots.index_usize (UScalar.cast UScalarTy.Usize pending.working_control.receive_cache.len) = ok core.option.Option.None := by
    simpa only [hempty] using array_index_get! pending.staged_slots (UScalar.cast UScalarTy.Usize pending.working_control.receive_cache.len) (by scalar_tac)
  obtain ⟨nextSlot, hsum, hsumval⟩ := uscalar_add_eq_ok (UScalar.cast UScalarTy.Usize pending.first_slot) (UScalar.cast UScalarTy.Usize pending.skipped) (by scalar_tac)
  have hnextSlot : nextSlot = UScalar.cast UScalarTy.Usize pending.working_control.receive_cache.len := by scalar_tac
  obtain ⟨skipped, hskippedNext, hskippedVal⟩ := uscalar_add_eq_ok pending.skipped 1#u8 (by scalar_tac)
  obtain ⟨remaining, hremainingNext, hremainingVal⟩ := uscalar_sub_eq_ok pending.remaining 1#u8 (by scalar_tac)
  let next : ReceiveKdf Context := {
    pending with
    working_control := advanced.state
    staged_slots := pending.staged_slots.set (UScalar.cast UScalarTy.Usize pending.working_control.receive_cache.len)
      (core.option.Option.Some { sequence := advanced.state.receive_sequence, material := Ratchet.msgKeyAt cr entry.refined.receive_chain count })
    skipped := skipped
    remaining := remaining
    request := { input := (cr.kdfChain (Ratchet.chainAt cr entry.refined.receive_chain count)).bytes, info := ratchet.SYM_RATCHET_INFO }
  }
  refine ⟨next, ?_, ?_⟩
  · simp only [ReceiveKdf.resume,
      ite_eq_right (show pending.remaining ≠ 0#u8 by scalar_tac),
      ite_eq_right (show pending.remaining ≠ 1#u8 by scalar_tac),
      hadvanced, hadvancedSequence, hadvancedSlot, lift, hget,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
      bind_tc_ok, capacity_eq_ok]
    simp only [beq_self_eq_true, ite_true,
      ite_eq_right (show ¬UScalar.cast UScalarTy.Usize pending.working_control.receive_cache.len ≥ UScalar.cast UScalarTy.Usize 50#u64 by scalar_tac),
      hsum, hnextSlot, hindex, core.option.Option.is_some,
      bind_tc_ok, ite_eq_right (show ¬advanced.state.receive_sequence ≥ pending.target by scalar_tac)]
    simp only [Bool.false_eq_true, ite_false]
    rw [hresponse]
    simp only [bind_tc_ok, hskippedNext, hremainingNext, RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new]
    rw [array_update_eq_ok _ _ _ (by scalar_tac)]
    rfl
  · refine ⟨hentry, hentryEq, hcontext, htarget, hfuture, hgap, ?_, hevicted, hfirstval,
      ⟨eviction, hevictionRefines, hfirst, ⟨hadvsend, hadvsequence, hadvlen, hadvprefix, hadvappended⟩⟩,
      ?_, ?_, ?_, ?_, rfl⟩
    · omega
    · simpa [next, hskipped] using hskippedVal
    · simpa [next, hremaining, Nat.sub_sub, Nat.add_assoc] using hremainingVal
    · exact FutureStagedRefines.append cr entry.refined.receive_chain entry.refined.control.receive_sequence.val _ count pending.staged_slots hstaging
        _ _ (by scalar_tac) (by omega) (by omega)
    · simp only [next, Ratchet.chainAt, Function.iterate_succ_apply']

/-- Every admitted future request, that is, one whose target skips at most 50 keys, starts the exact private derivation invariant, whatever the cache holds: the continuation is admitted with the production eviction of exactly the excess oldest cached keys and stages its derivations after the surviving keys. -/
theorem relative_begin_receive_future
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (h : ratchet.refined.ValidRefined entry.refined)
    (hfuture : entry.refined.control.receive_sequence.val < target.val)
    (hgap : target.val - entry.refined.control.receive_sequence.val - 1 ≤ 50) :
    ∃ pending, begin_receive entry target context = ok (ReceiveEffect.ReceiveKdfRequested pending) ∧
      RelativeFutureKdf cr entry context target 0 pending := by
  have hwf : entry.refined.control.Wf := h.control.capacity
  have hlen50 : entry.refined.control.receive_cache.len.val ≤ 50 := hwf
  obtain ⟨derivations, evictions, hplan, hderivations, hevictions⟩ :=
    plan_receive_until_accept entry.refined.control target hfuture (by omega)
  obtain ⟨skipped, hskipped, hskippedval⟩ := uscalar_sub_eq_ok derivations 1#u64 (by scalar_tac)
  have hskv : skipped.val = target.val - entry.refined.control.receive_sequence.val - 1 := by
    simp at hskippedval
    omega
  have hev50 : evictions.val ≤ 50 := by omega
  have hcastD : (UScalar.cast UScalarTy.U8 derivations).val = derivations.val := by
    have hd51 : derivations.val ≤ 51 := by omega
    clear hplan
    scalar_tac
  have hcastE : (UScalar.cast UScalarTy.U8 evictions).val = evictions.val :=
    u64_cast_u8_val_of_le evictions hev50
  have hcastS : (UScalar.cast UScalarTy.U8 skipped).val = skipped.val :=
    u64_cast_u8_val_of_le skipped (by omega)
  obtain ⟨eviction, hevict, hevs, hevr, hevlen, hkept, -, -, -, -⟩ :=
    evict_oldest_receive_keys_spec entry.refined.control (UScalar.cast UScalarTy.U8 evictions) hwf
      h.control.unique (by omega)
  have hvacant := future_receive_destinations_are_vacant_true entry.refined eviction.kept
    (UScalar.cast UScalarTy.U8 skipped) (by omega) hlen50
    (fun i hi hj => h.slots.empty i hi (by omega))
  obtain ⟨slots, hslots, hslotsempty⟩ := empty_material_slots_exact
  have hboundval : ¬50 < skipped.val := by omega
  have hcap64 : UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.Usize 50#u64) = 50#u64 := by
    apply UScalar.eq_of_val_eq
    simp_scalar
  have hevgt : ¬evictions > 50#u64 := u64_not_gt_50 evictions hev50
  have hev50val : ¬50 < evictions.val := by omega
  have hnonzero : derivations ≠ 0#u64 := by scalar_tac
  let pending : ReceiveKdf Context := {
    entry, context, target, working_control := eviction.state, staged_slots := slots,
    first_slot := eviction.kept, skipped := 0#u8,
    evicted := UScalar.cast UScalarTy.U8 evictions,
    remaining := UScalar.cast UScalarTy.U8 derivations,
    request := { input := entry.refined.receive_chain.bytes, info := ratchet.SYM_RATCHET_INFO }
  }
  refine ⟨pending, ?_, ?_⟩
  · simp [begin_receive, hplan, hnonzero, hskipped, hboundval, lift, capacity_eq_ok, hcap64, hevgt,
      hev50val, hevict, hvacant, RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new, hslots,
      pending]
  · refine ⟨h, rfl, rfl, rfl, hfuture, hgap, by omega, ?_, ?_,
      ⟨eviction, ⟨hevict, hevs, hevr, hevlen⟩, rfl,
        ⟨rfl, by simp [pending], by simp [pending], fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩,
      rfl, ?_, ⟨by simp, fun i hi _ => hslotsempty i hi⟩, ?_, rfl⟩
    · show (UScalar.cast UScalarTy.U8 evictions).val = _
      rw [hcastE, hevictions]
    · show eviction.kept.val = _ - (UScalar.cast UScalarTy.U8 evictions).val
      rw [hkept]
    · show (UScalar.cast UScalarTy.U8 derivations).val = _
      omega
    · simp [pending, Ratchet.chainAt]

/-- A completed future transaction retains exactly the cache that survives its admitted eviction and the newly derived skipped keys. The target skips at most 50 keys; the transaction evicts exactly the excess of the cached keys plus the skipped keys over the capacity of 50, computed from the entry control state by the production eviction; the committed cache begins with the surviving entries and continues with the skipped sequence numbers, staged from the first slot after the surviving keys. -/
structure RelativeFuturePending
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial) : Prop where
  entryValid : ratchet.refined.ValidRefined entry.refined
  future : entry.refined.control.receive_sequence.val < target.val
  gapBound : target.val - entry.refined.control.receive_sequence.val - 1 ≤ 50
  evictedCount : pending.evicted.val = entry.refined.control.receive_cache.len.val +
    (target.val - entry.refined.control.receive_sequence.val - 1) - 50
  firstSlot : pending.first_slot.val = entry.refined.control.receive_cache.len.val - pending.evicted.val
  eviction : ∃ eviction : ReceiveEviction,
    EvictionRefines entry.refined.control pending.evicted eviction ∧ pending.first_slot = eviction.kept ∧
    ∀ i, i < eviction.kept.val →
      pending.committed_control.receive_cache.entries.val[i]! = eviction.state.receive_cache.entries.val[i]!
  skipped : pending.skipped.val = target.val - entry.refined.control.receive_sequence.val - 1
  committedSend : pending.committed_control.send_sequence = entry.refined.control.send_sequence
  committedReceive : pending.committed_control.receive_sequence = target
  committedLength : pending.committed_control.receive_cache.len.val =
    pending.first_slot.val + (target.val - entry.refined.control.receive_sequence.val - 1)
  cacheAppended : ∀ j, j < target.val - entry.refined.control.receive_sequence.val - 1 →
    (pending.committed_control.receive_cache.entries.val[pending.first_slot.val + j]!).val =
      entry.refined.control.receive_sequence.val + j + 1
  staging : FutureStagedRefines cr entry.refined.receive_chain entry.refined.control.receive_sequence.val
    pending.first_slot.val (target.val - entry.refined.control.receive_sequence.val - 1) pending.staged_slots
  finalChain : pending.final_receive_chain = Ratchet.chainAt cr entry.refined.receive_chain (target.val - entry.refined.control.receive_sequence.val)
  targetSequence : pending.target_sequence = target
  targetMaterial : pending.target_material = Ratchet.msgKeyAt cr entry.refined.receive_chain (target.val - entry.refined.control.receive_sequence.val - 1)

/-- The surviving keys and the skipped keys of a completed relative future transaction fit into the capacity of 50, the first staging slot is `min len (50 - gap)`, and an evicting transaction fills the capacity exactly. -/
theorem RelativeFuturePending.first_add_gap
    {cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT}
    {entry : ConcreteRatchetKernel} {target : Std.U64}
    {pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial}
    (h : RelativeFuturePending cr entry target pending) :
    pending.first_slot.val + (target.val - entry.refined.control.receive_sequence.val - 1) ≤ 50 ∧
      (0 < pending.evicted.val →
        pending.first_slot.val + (target.val - entry.refined.control.receive_sequence.val - 1) = 50) ∧
      (pending.evicted.val = 0 → pending.first_slot.val = entry.refined.control.receive_cache.len.val) ∧
      pending.evicted.val ≤ entry.refined.control.receive_cache.len.val ∧
      pending.first_slot.val = min entry.refined.control.receive_cache.len.val
        (50 - (target.val - entry.refined.control.receive_sequence.val - 1)) := by
  have h1 := h.evictedCount
  have h2 := h.firstSlot
  have h3 := h.gapBound
  have h4 : entry.refined.control.receive_cache.len.val ≤ 50 := h.entryValid.control.capacity
  omega

/-- The open request carries the original entry/context and a fully refined future transaction. -/
def RelativeFutureOpen
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (opened : ReceiveOpen Context) : Prop :=
  ∃ pending, opened.entry = entry ∧ opened.context = context ∧
    opened.prepared = ratchet.refined.PreparedReceive.PreparedReceiveFutureCase pending ∧
    RelativeFuturePending cr entry target pending

/-- The authentication target is absent from the private skipped-key cache. -/
theorem RelativeFuturePending.target_absent
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : RelativeFuturePending cr entry target pending) :
    lookup_receive_key pending.committed_control target = ok core.option.Option.None := by
  obtain ⟨hroom, -, -, hevle, -⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  obtain ⟨-, -, hsurv, -, -, -⟩ :=
    evict_oldest_receive_keys_facts h.entryValid.control.capacity h.entryValid.control.unique hev.evict hevle
  apply lookup_receive_key_of_not_mem _ _ (show pending.committed_control.Wf from by
    change pending.committed_control.receive_cache.len.val ≤ 50
    rw [h.committedLength]
    exact hroom)
  intro hmem
  obtain ⟨i, hi, heq⟩ := (mem_cacheSeqs_iff _ _).1 hmem
  by_cases hold : i < pending.first_slot.val
  · have hik : i < eviction.kept.val := by rw [← hfirst]; exact hold
    obtain ⟨hsrc, hentry, -⟩ := hsurv i hik
    have hpast := h.entryValid.control.past
      (entry.refined.control.receive_cache.entries.val[(eviction.sources.val[i]!).val]!).val
      ((mem_cacheSeqs_iff _ _).2 ⟨_, hsrc, rfl⟩)
    rw [hprefix i hik, hentry] at heq
    have hfuture := h.future
    omega
  · have happended := h.cacheAppended (i - pending.first_slot.val) (by have hlen := h.committedLength; omega)
    rw [Nat.add_sub_of_le (by omega), heq] at happended
    have hlen := h.committedLength
    have hfuture := h.future
    omega

/-- Every transaction satisfying the semantic staging invariant passes production validation. -/
theorem RelativeFuturePending.valid
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : RelativeFuturePending cr entry target pending) :
    ratchet.refined.pending_receive_is_valid entry.refined pending target = ok true := by
  obtain ⟨hroom, hfull, hzero, -, -⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  have hwf : entry.refined.control.receive_cache.len.val ≤ 50 := h.entryValid.control.capacity
  have hskip := h.skipped
  refine ratchet.refined.pending_receive_is_valid_true entry.refined pending target eviction
    h.targetSequence h.future hev.evict hfirst hev.length
    h.committedSend h.committedReceive hskip
    (by rw [hskip]; exact hroom) (fun hpos => by rw [hskip]; exact hfull hpos) hwf
    (fun _ i hi => h.entryValid.slots.live h.entryValid.control.capacity i hi)
    (by rw [hskip]; exact h.committedLength)
    (h.target_absent cr entry target pending)
    (fun i hi => hprefix i (by rw [← hfirst]; exact hi))
    (fun i hlo hi => h.entryValid.slots.empty i hlo hi)
    (fun hlt => h.entryValid.slots.empty _ (by
      by_cases hE : pending.evicted.val = 0
      · have := hzero hE
        omega
      · have := hfull (by omega)
        omega) hlt)
    (fun i hi hj => h.staging.empty i hi (Or.inr (by rw [hskip] at hj; exact hj))) ?_
  intro j hj
  obtain ⟨cached, hcached, hsequence, _⟩ := h.staging.staged j (by rw [hskip] at hj; exact hj)
  refine ⟨cached, hcached, hsequence, UScalar.eq_of_val_eq ?_⟩
  rw [hsequence]
  exact h.cacheAppended j (by rw [hskip] at hj; exact hj)

/-- The last canonical KDF response produces the exact validated future open phase. -/
theorem RelativeFutureKdf.resume_last
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64) (count : Nat)
    (pending : ReceiveKdf Context)
    (h : RelativeFutureKdf cr entry context target count pending)
    (hlast : pending.remaining.val = 1) (response : ratchet.RatchetKdfResponse)
    (hresponse : ResponseRefines cr (Ratchet.chainAt cr entry.refined.receive_chain count) response) :
    ∃ opened, pending.resume response = ok (ReceiveEffect.ReceiveOpenRequested opened) ∧
      RelativeFutureOpen cr entry context target opened := by
  have hcount : count = target.val - entry.refined.control.receive_sequence.val - 1 := by
    have hremaining := h.remaining
    have hposition := h.position
    omega
  obtain ⟨eviction, hev, hfirst, hcontrol⟩ := h.eviction
  have hevrs : eviction.state.receive_sequence.val = entry.refined.control.receive_sequence.val := by
    rw [hev.receiveSequence]
  have hevlen : eviction.state.receive_cache.len.val = pending.first_slot.val := by
    rw [hev.length, hfirst]
  have hmax : pending.working_control.receive_sequence ≠ core.num.U64.MAX := by
    have hsequence := hcontrol.receiveSequence
    have hfuture := h.future
    simp only [core.num.U64.MAX, U64.rMax]
    scalar_tac
  obtain ⟨advanced, hadvanced, hadvsequence, hadvsend, hadvcache, hadvresult⟩ :=
    advance_receive_target_ok pending.working_control hmax
  have hadvtarget : advanced.state.receive_sequence = target := by
    have hsequence := hcontrol.receiveSequence
    have hfuture := h.future
    scalar_tac
  let transaction : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial := {
    committed_control := advanced.state,
    final_receive_chain := cr.kdfChain (Ratchet.chainAt cr entry.refined.receive_chain count),
    staged_slots := pending.staged_slots,
    target_sequence := target,
    target_material := cr.kdfMsg (Ratchet.chainAt cr entry.refined.receive_chain count),
    first_slot := pending.first_slot, skipped := pending.skipped, evicted := pending.evicted
  }
  have htransaction : RelativeFuturePending cr entry target transaction := by
    refine ⟨h.entryValid, h.future, h.gapBound, h.evictedCount, h.firstSlot,
      ⟨eviction, hev, hfirst, fun i hi => by
        simpa only [transaction, hadvcache] using hcontrol.cachePrefix i (by rw [hev.length]; exact hi)⟩,
      h.skipped.trans hcount, hadvsend.trans (hcontrol.sendSequence.trans hev.sendSequence), hadvtarget,
      ?_, ?_, by simpa only [transaction, hcount] using h.staging,
      ?_, rfl, by simp only [transaction, Ratchet.msgKeyAt, hcount]⟩
    · show advanced.state.receive_cache.len.val = pending.first_slot.val + _
      rw [hadvcache, hcontrol.cacheLength, hevlen, hcount]
    · intro j hj
      show (advanced.state.receive_cache.entries.val[pending.first_slot.val + j]!).val = _
      rw [hadvcache, ← hevlen, hcontrol.cacheAppended j (by omega), hevrs]
    · have hsteps : target.val - entry.refined.control.receive_sequence.val = count + 1 := by have hfuture := h.future; omega
      simp only [transaction, hsteps, Ratchet.chainAt, Function.iterate_succ_apply']
  refine ⟨{ entry, context, prepared := ratchet.refined.PreparedReceive.PreparedReceiveFutureCase transaction },
    ?_, ⟨transaction, rfl, rfl, rfl, htransaction⟩⟩
  simp only [ReceiveKdf.resume, ite_eq_right (show pending.remaining ≠ 0#u8 by scalar_tac),
    ite_eq_left (show pending.remaining = 1#u8 by scalar_tac), hadvanced, hadvresult,
    hadvtarget, h.targetEq, ite_true, bind_tc_ok]
  rw [hresponse]
  simp only [bind_tc_ok, h.entryEq, h.contextEq]
  have hvalid := htransaction.valid cr entry target transaction
  dsimp only [transaction] at hvalid
  simp only [hvalid, bind_tc_ok, ite_true, transaction]


/-- The remaining counter is a constructive bound for the exact extracted KDF execution. -/
theorem relative_future_kdf_trace_count
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (execute : KdfInterpreter)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64) (n : Nat) :
    ∀ (count : Nat) (pending : ReceiveKdf Context), pending.remaining.val = n →
      RelativeFutureKdf (withInterpreter cr execute) entry context target count pending →
      ∃ opened, ReceiveKdfTrace execute (ReceiveEffect.ReceiveKdfRequested pending)
          (ReceiveEffect.ReceiveOpenRequested opened) n ∧
        RelativeFutureOpen (withInterpreter cr execute) entry context target opened := by
  induction n with
  | zero =>
    intro count pending hremaining h
    have hpositive := h.position
    have hcounter := h.remaining
    omega
  | succ n ih =>
    intro count pending hremaining h
    have hresponse := interpreter_request_refines cr execute
      (Ratchet.chainAt (withInterpreter cr execute) entry.refined.receive_chain count) pending.request h.requestInput h.requestInfo
    by_cases hn : n = 0
    · obtain ⟨opened, hresume, hopen⟩ := h.resume_last (withInterpreter cr execute)
        entry context target count pending (by omega) (execute pending.request) hresponse
      exact ⟨opened, by simpa only [hn] using (ReceiveKdfTrace.step pending _ _ 0 hresume
          (ReceiveKdfTrace.refl (ReceiveEffect.ReceiveOpenRequested opened))), hopen⟩
    · obtain ⟨next, hresume, hnext⟩ := h.resume_more (withInterpreter cr execute)
        entry context target count pending (by omega) (execute pending.request) hresponse
      obtain ⟨opened, htrace, hopen⟩ := ih (count + 1) next
        (by have hleft := h.remaining; have hright := hnext.remaining; omega) hnext
      exact ⟨opened, ReceiveKdfTrace.step pending _ _ n hresume htrace, hopen⟩

/-- Any live semantic continuation reaches authentication in exactly its remaining KDF steps. -/
theorem RelativeFutureKdf.trace
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (execute : KdfInterpreter)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64) (count : Nat)
    (pending : ReceiveKdf Context)
    (h : RelativeFutureKdf (withInterpreter cr execute) entry context target count pending) :
    ∃ opened, ReceiveKdfTrace execute (ReceiveEffect.ReceiveKdfRequested pending)
        (ReceiveEffect.ReceiveOpenRequested opened) pending.remaining.val ∧
      RelativeFutureOpen (withInterpreter cr execute) entry context target opened :=
  relative_future_kdf_trace_count cr execute entry context target pending.remaining.val count pending rfl h


/-- An admitted future receive, that is, one whose target skips at most 50 keys, constructively reaches the ideal target's authentication phase, whatever the cache holds. -/
theorem relative_begin_receive_future_trace
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (execute : KdfInterpreter)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (h : ratchet.refined.ValidRefined entry.refined)
    (hfuture : entry.refined.control.receive_sequence.val < target.val)
    (hgap : target.val - entry.refined.control.receive_sequence.val - 1 ≤ 50) :
    ∃ pending opened,
      begin_receive entry target context = ok (ReceiveEffect.ReceiveKdfRequested pending) ∧
      ReceiveKdfTrace execute (ReceiveEffect.ReceiveKdfRequested pending)
        (ReceiveEffect.ReceiveOpenRequested opened) (target.val - entry.refined.control.receive_sequence.val) ∧
      RelativeFutureOpen (withInterpreter cr execute) entry context target opened := by
  obtain ⟨pending, hbegin, hpending⟩ := relative_begin_receive_future (withInterpreter cr execute) entry context target h hfuture hgap
  obtain ⟨opened, htrace, hopen⟩ := hpending.trace cr execute entry context target 0 pending
  exact ⟨pending, opened, hbegin, by simpa only [hpending.remaining, Nat.sub_zero] using htrace, hopen⟩

/-- The completed private control cache is, in slot order, the cached sequence numbers that survive the eviction followed by exactly the skipped sequences. -/
theorem RelativeFuturePending.cache_sequences
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : RelativeFuturePending cr entry target pending) :
    cacheSeqs pending.committed_control.receive_cache =
      keepNewerSequences pending.evicted.val (cacheSeqs entry.refined.control.receive_cache) ++
      (List.range (target.val - entry.refined.control.receive_sequence.val - 1)).map (fun j => entry.refined.control.receive_sequence.val + j + 1) := by
  obtain ⟨-, -, -, hevle, -⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  obtain ⟨-, hlive, -, -, -, -⟩ :=
    evict_oldest_receive_keys_facts h.entryValid.control.capacity h.entryValid.control.unique hev.evict hevle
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

/-- The completed relative derivation preserves structural control validity. -/
theorem RelativeFuturePending.control_valid
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : RelativeFuturePending cr entry target pending) : ValidControl pending.committed_control := by
  obtain ⟨hroom, -, -, -, -⟩ := h.first_add_gap
  apply h.entryValid.control.extend_sublist _ List.filter_sublist
    (target.val - entry.refined.control.receive_sequence.val - 1)
  · change pending.committed_control.receive_cache.len.val ≤ 50
    rw [h.committedLength]
    exact hroom
  · rw [h.committedReceive]
    have hf := h.future
    omega
  · exact h.cache_sequences cr entry target pending

/-- A future result publishes exactly the relative skipped derivations after the material that survives the eviction. With `E` the excess of the cached keys plus the skipped keys over the capacity of 50 (truncated at zero), the first `min len (50 - gap)` slots hold exactly the cached entries and materials that have at least `E` smaller cached sequence numbers, every such entry survives, and without eviction every old slot is kept in place. -/
structure RelativeFutureResult
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (published : ratchet.refined.RefinedRatchet ratchet.RatchetChain ratchet.RatchetChain ratchet.RatchetMaterial) : Prop where
  valid : ratchet.refined.ValidRefined published
  sendSequence : published.control.send_sequence = entry.refined.control.send_sequence
  receiveSequence : published.control.receive_sequence = target
  sendChain : published.send_chain = entry.refined.send_chain
  receiveChain : published.receive_chain = Ratchet.chainAt cr entry.refined.receive_chain
    (target.val - entry.refined.control.receive_sequence.val)
  length : published.control.receive_cache.len.val =
    min entry.refined.control.receive_cache.len.val (50 - (target.val - entry.refined.control.receive_sequence.val - 1)) +
    (target.val - entry.refined.control.receive_sequence.val - 1)
  survivors : ∀ i, i < min entry.refined.control.receive_cache.len.val
      (50 - (target.val - entry.refined.control.receive_sequence.val - 1)) →
    ∃ j, j < entry.refined.control.receive_cache.len.val ∧
      survivesEviction entry.refined.control.receive_cache (entry.refined.control.receive_cache.len.val +
        (target.val - entry.refined.control.receive_sequence.val - 1) - 50) j = true ∧
      published.receive_slots.val[i]! = entry.refined.receive_slots.val[j]! ∧
      published.control.receive_cache.entries.val[i]! = entry.refined.control.receive_cache.entries.val[j]!
  survivorsComplete : ∀ j, j < entry.refined.control.receive_cache.len.val →
    survivesEviction entry.refined.control.receive_cache (entry.refined.control.receive_cache.len.val +
      (target.val - entry.refined.control.receive_sequence.val - 1) - 50) j = true →
    ∃ i, i < min entry.refined.control.receive_cache.len.val
        (50 - (target.val - entry.refined.control.receive_sequence.val - 1)) ∧
      published.receive_slots.val[i]! = entry.refined.receive_slots.val[j]! ∧
      published.control.receive_cache.entries.val[i]! = entry.refined.control.receive_cache.entries.val[j]!
  materialPrefix : entry.refined.control.receive_cache.len.val +
      (target.val - entry.refined.control.receive_sequence.val - 1) ≤ 50 →
    ∀ i, i < entry.refined.control.receive_cache.len.val →
      published.receive_slots.val[i]! = entry.refined.receive_slots.val[i]!
  staged : ∀ j, j < target.val - entry.refined.control.receive_sequence.val - 1 →
    ∃ cached : ratchet.refined.CachedReceiveKey ratchet.RatchetMaterial,
      published.receive_slots.val[min entry.refined.control.receive_cache.len.val
        (50 - (target.val - entry.refined.control.receive_sequence.val - 1)) + j]! = core.option.Option.Some cached ∧
      cached.sequence.val = entry.refined.control.receive_sequence.val + j + 1 ∧
      cached.material = Ratchet.msgKeyAt cr entry.refined.receive_chain j
  targetAbsent : lookup_receive_key published.control target = ok core.option.Option.None

/-- Publishing a relative transaction establishes its full structural and material result. -/
theorem RelativeFuturePending.publication
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (pending : ratchet.refined.PendingReceive ratchet.RatchetChain ratchet.RatchetMaterial)
    (h : RelativeFuturePending cr entry target pending) :
    ∃ published, ratchet.refined.publish_future_receive entry.refined pending = ok published ∧
      RelativeFutureResult cr entry target published ∧ published.control = pending.committed_control := by
  obtain ⟨hroom, -, hzero, hevle, hmin⟩ := h.first_add_gap
  obtain ⟨eviction, hev, hfirst, hprefix⟩ := h.eviction
  have hwf := h.entryValid.control.capacity
  have hnodup := h.entryValid.control.unique
  obtain ⟨-, -, hsurv, -, hcomplete, hident⟩ := evict_oldest_receive_keys_facts hwf hnodup hev.evict hevle
  have hfirstv : pending.first_slot.val = eviction.kept.val := by rw [hfirst]
  have hskip := h.skipped
  have hE := h.evictedCount
  obtain ⟨published, hpublish, hcontrol, hsend, hreceive, hslots⟩ :=
    ratchet.refined.publish_future_receive_eviction_exact entry.refined pending eviction hwf hnodup
      hev.evict hfirst hevle (by rw [hskip]; exact hroom) (fun i hlo hi => h.entryValid.slots.empty i hlo hi)
  obtain ⟨out, hout, hvalid⟩ := h.entryValid.future_publication entry.refined pending eviction
    (h.control_valid cr entry target pending) hev.evict hevle hfirst
    (by rw [hskip]; exact h.committedLength) hprefix (by
      intro j hj
      obtain ⟨cached, hcached, hsequence, _⟩ := h.staging.staged j (by rw [hskip] at hj; exact hj)
      refine ⟨cached, hcached, UScalar.eq_of_val_eq ?_⟩
      rw [hsequence]
      exact (h.cacheAppended j (by rw [hskip] at hj; exact hj)).symm)
  have hout_eq : out = published := RustM.ok.inj (hout.symm.trans hpublish)
  refine ⟨published, hpublish, {
    valid := hout_eq ▸ hvalid
    sendSequence := by simpa only [hcontrol] using h.committedSend
    receiveSequence := by simpa only [hcontrol] using h.committedReceive
    sendChain := hsend
    receiveChain := hreceive.trans h.finalChain
    length := by rw [hcontrol, h.committedLength, hmin]
    survivors := ?_
    survivorsComplete := ?_
    materialPrefix := ?_
    staged := ?_
    targetAbsent := by simpa only [hcontrol] using h.target_absent cr entry target pending }, hcontrol⟩
  · intro i hi
    have hik : i < eviction.kept.val := by omega
    obtain ⟨hsrc, hentry, hsurvive⟩ := hsurv i hik
    refine ⟨_, hsrc, by rw [← hE]; exact hsurvive, ?_, ?_⟩
    · rw [hslots i (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [hcontrol, hprefix i hik, hentry]
  · intro j hj hsurvive
    obtain ⟨i, hik, hsi⟩ := hcomplete j hj (by rw [hE]; exact hsurvive)
    obtain ⟨-, hentry, -⟩ := hsurv i hik
    refine ⟨i, by omega, ?_, ?_⟩
    · rw [hslots i (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hsi]
    · rw [hcontrol, hprefix i hik, hentry, hsi]
  · intro hfit i hi
    have hz : pending.evicted.val = 0 := by omega
    have hfl := hzero hz
    rw [hslots i (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hident hz i (by omega)]
  · intro j hj
    obtain ⟨cached, hcached, hsequence, hmaterial⟩ := h.staging.staged j hj
    refine ⟨cached, ?_, hsequence, hmaterial⟩
    rw [← hmin, hslots _ (by omega), ite_eq_left (by omega)]
    exact hcached

/-- Any successful callback publishes the exact structurally valid relative future result. -/
theorem RelativeFutureOpen.finish_some {Context Plaintext : Type}
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (opened : ReceiveOpen Context)
    (h : RelativeFutureOpen cr entry context target opened)
    (plaintext : Plaintext) :
    ∃ published, opened.finish (core.option.Option.Some plaintext) =
        ok ({ refined := published }, core.option.Option.Some plaintext) ∧
      RelativeFutureResult cr entry target published := by
  obtain ⟨pending, hentry, _, hphase, hpending⟩ := h
  obtain ⟨published, hpublish, hkernel, _⟩ := hpending.publication cr entry target pending
  refine ⟨published, ?_, hkernel⟩
  simp only [ReceiveOpen.finish, hphase, hentry, hpublish, bind_tc_ok]

/-- Authentication receives exactly the ideal target material. -/
theorem RelativeFutureOpen.material_exact {Context : Type}
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (opened : ReceiveOpen Context)
    (h : RelativeFutureOpen cr entry context target opened) :
    opened.material = ok (core.option.Option.Some (Ratchet.msgKeyAt cr entry.refined.receive_chain (target.val - entry.refined.control.receive_sequence.val - 1))) := by
  obtain ⟨pending, _, _, hphase, hpending⟩ := h
  simp only [ReceiveOpen.material, hphase, hpending.targetMaterial]


end beaconcrypt_core.ratchet.concrete

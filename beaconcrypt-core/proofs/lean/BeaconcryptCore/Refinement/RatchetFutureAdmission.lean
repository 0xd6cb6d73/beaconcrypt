import BeaconcryptCore.Refinement.RatchetFutureRefinement
import BeaconcryptCore.Refinement.RatchetReceiveLoopExact

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open beaconcrypt_core.ratchet.control

set_option maxHeartbeats 1000000
set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace beaconcrypt_core.ratchet.concrete

variable {AD PT CT Context : Type}

/-- The production empty-slot constructor creates fifty empty material cells. -/
theorem empty_material_slots_exact :
    ∃ slots, ratchet.refined.empty_material_slots ratchet.RatchetMaterial = ok slots ∧
      ∀ i, i < 50 → slots.val[i]! = core.option.Option.None := by
  refine ⟨_, rfl, ?_⟩
  change ∀ i, i < 50 → (List.replicate 50 (core.option.Option.None : core.option.Option (ratchet.refined.CachedReceiveKey ratchet.RatchetMaterial)))[i]! = core.option.Option.None
  intro i hi
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (List.replicate 50 (core.option.Option.None : core.option.Option (ratchet.refined.CachedReceiveKey ratchet.RatchetMaterial))).length by simpa using hi), List.getElem_replicate, Option.getD_some]

/-- The live sequences of a represented control state are pairwise distinct. -/
theorem control_liveSequences_nodup
    {cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT}
    {origin : ratchet.RatchetChain}
    {receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial}
    {st : RatchetState} (h : Refines cr origin receive st) :
    (liveSequences st.receive_cache).Nodup := by
  rw [← cacheSeqs_eq_liveSequences]
  refine h.cache.nodup_iff.2 ?_
  have hm : receive.skipped.map (fun p => p.1 + 1) = (receive.skipped.map Prod.fst).map (· + 1) := by
    rw [List.map_map]
    rfl
  rw [hm]
  exact h.nodup.map (fun a b hab => by simpa using hab)

/-- The destination check of a future receive accepts every bounded window whose slots at or beyond the entry cache length are empty. -/
theorem future_receive_destinations_are_vacant_true {SendChain ReceiveChain Material : Type}
    (state : ratchet.refined.RefinedRatchet SendChain ReceiveChain Material) (first skipped : Std.U8)
    (hcap : first.val + skipped.val ≤ 50) (hlen : state.control.receive_cache.len.val ≤ 50)
    (hempty : ∀ i, state.control.receive_cache.len.val ≤ i → i < first.val + skipped.val →
      state.receive_slots.val[i]! = core.option.Option.None) :
    ratchet.refined.future_receive_destinations_are_vacant state first skipped = ok true := by
  obtain ⟨fin, hfin, hfinval⟩ := uscalar_add_eq_ok (UScalar.cast UScalarTy.Usize first)
    (UScalar.cast UScalarTy.Usize skipped) (by scalar_tac)
  simp only [ratchet.refined.future_receive_destinations_are_vacant, RatchetState.receive_cache_len,
    lift, bind_tc_ok, hfin, capacity_eq_ok,
    ite_eq_right (by scalar_tac : ¬fin > UScalar.cast UScalarTy.Usize 50#u64)]
  by_cases hle : fin ≤ UScalar.cast UScalarTy.Usize state.control.receive_cache.len
  · simp only [ite_eq_left hle]
  · obtain ⟨rest, hrest, hrestval⟩ := uscalar_sub_eq_ok fin
      (UScalar.cast UScalarTy.Usize state.control.receive_cache.len) (by scalar_tac)
    simp only [ite_eq_right hle, hrest, bind_tc_ok]
    apply ratchet.refined.refined_receive_slots_are_empty_true
    · scalar_tac
    · intro i hi hj
      exact hempty i (by scalar_tac) (by scalar_tac)

/-- Every admitted future request, that is, one whose target skips at most 50 keys, starts the exact private derivation invariant, whatever the cache holds: the continuation is admitted with the production eviction of exactly the excess oldest cached keys and stages its derivations after the surviving keys. -/
theorem KernelRefines.begin_receive_future
    (cr : Ratchet.Crypto ratchet.RatchetChain ratchet.RatchetMaterial AD PT CT)
    (origin : ratchet.RatchetChain)
    (send : Ratchet.SendState ratchet.RatchetChain)
    (receive : Ratchet.RecvState ratchet.RatchetChain ratchet.RatchetMaterial)
    (entry : ConcreteRatchetKernel) (context : Context) (target : Std.U64)
    (h : KernelRefines cr origin send receive entry)
    (hfuture : receive.n < target.val)
    (hgap : target.val - receive.n - 1 ≤ 50) :
    ∃ pending, begin_receive entry target context = ok (ReceiveEffect.ReceiveKdfRequested pending) ∧
      FutureKdfRefines cr origin send receive entry context target 0 pending := by
  have hseq := h.receiveControl.seq
  have hwf := h.receiveControl.wf
  have hlen50 : entry.refined.control.receive_cache.len.val ≤ 50 := hwf
  obtain ⟨derivations, evictions, hplan, hderivations, hevictions⟩ :=
    plan_receive_until_accept entry.refined.control target (by omega) (by omega)
  obtain ⟨skipped, hskipped, hskippedval⟩ := uscalar_sub_eq_ok derivations 1#u64 (by scalar_tac)
  have hskv : skipped.val = target.val - receive.n - 1 := by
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
  have hEv : (UScalar.cast UScalarTy.U8 evictions).val =
      entry.refined.control.receive_cache.len.val + (target.val - receive.n - 1) - 50 := by
    rw [hcastE, hevictions, hseq]
  obtain ⟨eviction, hevict, hevs, hevr, hevlen, hkept, -, -, -, -⟩ :=
    evict_oldest_receive_keys_spec entry.refined.control (UScalar.cast UScalarTy.U8 evictions) hwf
      (control_liveSequences_nodup h.receiveControl) (by omega)
  have hvacant := future_receive_destinations_are_vacant_true entry.refined eviction.kept
    (UScalar.cast UScalarTy.U8 skipped) (by omega) hlen50
    (fun i hi _ => h.slotsAboveLenEmpty i hi (by omega))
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
    · exact hEv
    · show eviction.kept.val = _ - (UScalar.cast UScalarTy.U8 evictions).val
      rw [hkept]
    · show (UScalar.cast UScalarTy.U8 derivations).val = _
      omega
    · simpa [pending, Ratchet.chainAt] using congrArg RatchetChain.bytes h.receiveChain

end beaconcrypt_core.ratchet.concrete

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesStep
/-! The literal opaque receive controller preserves its saved entry through every continuation. Optional failure rolls back only the kernel, leaving actual callback state at the reached poststate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RawCtxChainReceive

/-- The original entry carried by each opaque receive phase. -/
def entryH : Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext → KernelH
  | .rejected entry _ => entry
  | .kdfRequested pending => pending.entry
  | .openRequested pending => pending.entry

/-- Every admission branch retains its exact entry and uses that entry's receive chain for a future-window request. -/
theorem begin_fields (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext) :
    entryH (normalBegin kernel target context) = kernel ∧
    (match normalBegin kernel target context with
      | .kdfRequested pending => pending.request = kernel.receive_chain
      | _ => True) := by
  have actual : ∃ result, beginReceive kernel target context = ok result ∧ entryH result = kernel ∧
      (match result with | .kdfRequested pending => pending.request = kernel.receive_chain | _ => True) := by
    obtain ⟨plan, hplan⟩ := control.plan_receive_until_total kernel.control target
    cases hseq : plan.sequence <;> simp only [beginReceive, hplan, bind_tc_ok, hseq, rejected]
    all_goals try exact ⟨_, rfl, rfl, True.intro⟩
    rename_i sequence
    split
    · obtain ⟨prepared, hprepared⟩ := refined.prepare_cached_receive_total kernel sequence
      cases prepared <;> simp [hprepared, entryH]
    · obtain ⟨skipped, hskipped, _⟩ := control.uscalar_sub_eq_ok plan.derivations 1#u64 (by scalar_tac)
      simp only [hskipped, bind_tc_ok, lift, control.capacity_eq_ok]
      split_ifs
      · exact ⟨_, rfl, rfl, True.intro⟩
      · exact ⟨_, rfl, rfl, True.intro⟩
      · obtain ⟨found, hfound⟩ := control.evict_oldest_receive_keys_ok kernel.control
          (UScalar.cast UScalarTy.U8 plan.evictions)
        simp only [hfound, bind_tc_ok]
        cases found with
        | none => exact ⟨_, rfl, rfl, True.intro⟩
        | some eviction =>
          obtain ⟨vacant, hvacant⟩ := refined.future_receive_destinations_are_vacant_ok kernel eviction.kept
            (UScalar.cast UScalarTy.U8 skipped)
          cases vacant <;> simp only [hvacant, refined.empty_material_slots, bind_tc_ok, Bool.false_eq_true,
            ite_false, ite_true, RustM.ok.injEq, entryH]
          all_goals first | exact ⟨_, rfl, rfl, True.intro⟩ | exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨result, executed, saved, request⟩ := actual
  have same := RustM.ok.inj ((normalBegin_exact kernel target context).symm.trans executed)
  rw [same]
  exact ⟨saved, request⟩

/-- Every admission branch saves the exact original opaque kernel, including cache hits and refusals. -/
theorem begin_entry (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext) :
    entryH (normalBegin kernel target context) = kernel := (begin_fields kernel target context).1

/-- Every actual typed resumption preserves the saved kernel, independently of its control validity or chain payload. -/
theorem resume_fields (pending : Kdf ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext)
    (reply : ChainH × RatchetMaterial) : entryH (normalResume pending reply) = pending.entry ∧
      (match normalResume pending reply with | .kdfRequested next => next.request = reply.1 | _ => True) := by
  have actual : ∃ result, resume pending (ok reply) = ok result ∧ entryH result = pending.entry ∧
      (match result with | .kdfRequested next => next.request = reply.1 | _ => True) := by
    by_cases hzero : pending.remaining = 0#u8
    · simp [resume, hzero, rejected, entryH]
    · simp only [resume, hzero, ite_false]
      split
      · obtain ⟨advanced, hadvanced⟩ := control.advance_receive_target_total pending.working_control
        cases hseq : advanced.sequence <;> simp only [hadvanced, hseq, bind_tc_ok, rejected]
        all_goals try exact ⟨_, rfl, rfl, True.intro⟩
        rename_i sequence
        obtain ⟨valid, hvalid⟩ := refined.pending_receive_is_valid_ok pending.entry
          ⟨advanced.state, reply.1, pending.staged_slots, sequence, reply.2, pending.first_slot, pending.skipped,
            pending.evicted⟩
          pending.target
        simp only [hvalid, bind_tc_ok]
        repeat' first | exact ⟨_, rfl, rfl, True.intro⟩ | split
      · obtain ⟨advanced, hadvanced⟩ := control.advance_receive_ok pending.working_control
        cases hseq : advanced.sequence <;> cases hslot : advanced.slot <;>
          simp only [hadvanced, hseq, hslot, lift, bind_tc_ok, rejected]
        all_goals try exact ⟨_, rfl, rfl, True.intro⟩
        rename_i sequence slot
        obtain ⟨logical, hlogical⟩ := control.RatchetState.receive_key_at_total advanced.state slot
        obtain ⟨nextSlot, hnextSlot, _⟩ := control.uscalar_add_eq_ok
          (UScalar.cast UScalarTy.Usize pending.first_slot) (UScalar.cast UScalarTy.Usize pending.skipped)
          (by scalar_tac)
        cases logical <;> simp only [hlogical, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          core.U64.Insts.CoreCmpPartialEqU64, control.capacity_eq_ok, hnextSlot, bind_tc_ok,
          Bool.false_eq_true, ite_false]
        all_goals try exact ⟨_, rfl, rfl, True.intro⟩
        repeat' first | exact ⟨_, rfl, rfl, True.intro⟩ | split
        all_goals simp only [control.array_index_eq_ok pending.staged_slots (UScalar.cast UScalarTy.Usize slot)
          (by scalar_tac), BeaconcryptCore.core_option_is_some_eq_ok, bind_tc_ok, ite_self, RustM.ok.injEq, entryH]
        all_goals try exact ⟨_, rfl, rfl, True.intro⟩
        obtain ⟨skipped, hskipped, _⟩ := control.uscalar_add_eq_ok pending.skipped 1#u8 (by scalar_tac)
        obtain ⟨remaining, hremaining, _⟩ := control.uscalar_sub_eq_ok pending.remaining 1#u8 (by scalar_tac)
        simp only [hskipped, hremaining, control.array_update_eq_ok pending.staged_slots
          (UScalar.cast UScalarTy.Usize slot) (.Some ⟨sequence, reply.2⟩) (by scalar_tac), bind_tc_ok]
        repeat' first | exact ⟨_, rfl, rfl, True.intro⟩ | exact ⟨_, rfl, rfl, rfl⟩ | split
  obtain ⟨result, executed, saved, request⟩ := actual
  have same := RustM.ok.inj ((normalResume_exact pending reply).symm.trans executed)
  rw [same]
  exact ⟨saved, request⟩

/-- Every actual typed resumption retains the original saved kernel. -/
theorem resume_entry (pending : Kdf ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext)
    (reply : ChainH × RatchetMaterial) : entryH (normalResume pending reply) = pending.entry :=
  (resume_fields pending reply).1

/-- Cached and future publication preserve the actual optional opening reply. -/
theorem finish_reply (pending : RawCtxInterpretedOpening.Opening ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext)
    (reply : core.option.Option RawCtxWholeOwner.Decrypted) : (normalFinish pending reply).2 = reply := by
  have actual : ∃ kernel, RawCtxInterpretedOpening.finish pending reply = ok (kernel, reply) := by
    cases reply with
    | none => exact ⟨pending.entry, rfl⟩
    | some value =>
      cases hprepared : pending.prepared with
      | PreparedReceiveCachedCase prepared =>
        obtain ⟨published, hpublish⟩ := refined.publish_cached_receive_ok pending.entry prepared
        exact ⟨published, by simp only [RawCtxInterpretedOpening.finish, hprepared, hpublish, bind_tc_ok]⟩
      | PreparedReceiveFutureCase prepared =>
        obtain ⟨published, hpublish⟩ := refined.publish_future_receive_ok pending.entry prepared
        exact ⟨published, by simp only [RawCtxInterpretedOpening.finish, hprepared, hpublish, bind_tc_ok]⟩
  obtain ⟨kernel, executed⟩ := actual
  exact congrArg Prod.snd (RustM.ok.inj ((normalFinish_exact pending reply).symm.trans executed))

/-- Optional failure of the complete opaque receive program restores only its saved kernel for every stateful interpreter and reached poststate. -/
theorem program_failure_entry {S I : Type} {base : OracleSpec I}
    (impl : QueryImpl (ReceiveSpec ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT S (OracleComp base)))
    (effect : Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) (before : S)
    (result : (KernelH × core.option.Option RawCtxWholeOwner.Decrypted) × S)
    (supported : result ∈ support ((simulateQ impl (program effect)).run before))
    (failed : result.1.2 = .None) : result.1.1 = entryH effect := by
  generalize hdepth : effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect before with
  | h depth ih =>
    cases effect with
    | rejected entry context =>
      simp only [program, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      rfl
    | openRequested pending =>
      simp only [program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        simulateQ_pure, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨reply, _called, rfl⟩ := supported
      have denied : reply.1 = .None := (finish_reply pending reply.1).symm.trans failed
      rw [denied, finish_none]
      rfl
    | kdfRequested pending =>
      rw [program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨reply, _called, tail⟩ := supported
      have saved := ih _ (hdepth ▸ normalResume_rank pending reply.1) _ reply.2 tail rfl
      exact saved.trans (resume_entry pending reply.1)

/-- Every actual optional failure of an opaque receive restores the exact input kernel and retains the reached callback state. -/
theorem execute_failure_entry {S I : Type} {base : OracleSpec I}
    (impl : QueryImpl (ReceiveSpec ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT S (OracleComp base)))
    (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext) (before : S)
    (result : (KernelH × core.option.Option RawCtxWholeOwner.Decrypted) × S)
    (supported : result ∈ support ((simulateQ impl (execute kernel target context)).run before))
    (failed : result.1.2 = .None) : result.1.1 = kernel :=
  (program_failure_entry impl (normalBegin kernel target context) before result supported failed).trans
    (begin_entry kernel target context)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.entryH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.entryH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.begin_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.begin_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.begin_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.begin_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.resume_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.resume_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.resume_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.resume_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.finish_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.finish_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.program_failure_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.program_failure_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.execute_failure_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.execute_failure_entry

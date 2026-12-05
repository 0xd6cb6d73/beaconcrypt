-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
/-! Material interpretation for the actual handle-based receive controller. It retains every admission, skip, cache, malformed-window, optional-opening and rollback branch, with arbitrary chain handles and noninjective material maps. The callback equations here are local transport lemmas; the concrete CTX service must discharge them before any security endpoint. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive
open RawCtxChainReceive RawCtxMaterialInterpretation RawCtxInterpretedOpening
variable {Send Receive : Type}
private theorem map_branch {Input Output : Type} (f : Input → Output) (condition : Prop)
    [Decidable condition] (yes no : RustM Input) :
    f <$> (if condition then yes else no) = (if condition then f <$> yes else f <$> no) := by
  by_cases held : condition <;> simp only [held, ite_true, ite_false]

def mapKdf {Material Value Context : Type} (interpret : Material → Value)
    (pending : Kdf Send Receive Material Context) : Kdf Send Receive Value Context :=
  ⟨mapRefined interpret pending.entry, pending.context, pending.target, pending.working_control,
    mapArray (mapOption (mapCached interpret)) pending.staged_slots, pending.first_slot,
    pending.skipped, pending.evicted, pending.remaining, pending.request⟩

def mapEffect {Material Value Context : Type} (interpret : Material → Value) :
    Effect Send Receive Material Context → Effect Send Receive Value Context
  | .rejected entry context => .rejected (mapRefined interpret entry) context
  | .kdfRequested pending => .kdfRequested (mapKdf interpret pending)
  | .openRequested opening => .openRequested (mapOpening interpret opening)

private theorem pending_step_valid_map {Material Value Context : Type} (interpret : Material → Value)
    (pending : Kdf Send Receive Material Context) (committed : ratchet.control.RatchetState)
    (chain : Receive) (material : Material) (target : Std.U64) :
    pending_receive_is_valid (mapRefined interpret pending.entry)
      ⟨committed, chain, mapArray (mapOption (mapCached interpret)) pending.staged_slots,
        target, interpret material, pending.first_slot, pending.skipped, pending.evicted⟩ pending.target =
    pending_receive_is_valid pending.entry
      ⟨committed, chain, pending.staged_slots, target, material, pending.first_slot, pending.skipped,
        pending.evicted⟩
        pending.target :=
  pending_valid_map interpret pending.entry
    ⟨committed, chain, pending.staged_slots, target, material, pending.first_slot, pending.skipped,
      pending.evicted⟩ pending.target

private theorem update_cached_map {Material Value : Type} (interpret : Material → Value)
    (slots : Std.Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
    (index : Std.Usize) (sequence : Std.U64) (material : Material) :
    Array.update (mapArray (mapOption (mapCached interpret)) slots) index
        (.Some ⟨sequence, interpret material⟩) =
      mapArray (mapOption (mapCached interpret)) <$>
        Array.update slots index (.Some ⟨sequence, material⟩) :=
  mapArray_update (mapOption (mapCached interpret)) slots index (.Some ⟨sequence, material⟩)

/-- Interpretation retains every source resume branch and its complete step result, without injective material values. -/
theorem resume_map {Material Value Context : Type} (interpret : Material → Value)
    (pending : Kdf Send Receive Material Context) (step : RustM (Receive × Material)) :
    resume (mapKdf interpret pending) ((fun result => (result.1, interpret result.2)) <$> step) =
      mapEffect interpret <$> resume pending step := by
  simp only [resume, mapKdf, map_branch, map_bind, bind_map_left, rejected, rust_map_ok, mapEffect,
    pending_step_valid_map, mapArray_index, option_is_some_map, update_cached_map]
  congr 1
  congr 1
  all_goals
    congr 1
    funext advanced
    cases present : advanced.sequence
  all_goals simp only [map_branch, map_bind, rust_map_ok, mapEffect, mapOpening, mapPrepared, mapPending]
  all_goals cases slot : advanced.slot
  all_goals simp only [map_branch, map_bind, rust_map_ok, mapEffect, mapKdf]

/-- The future-destination vacancy check reads only the control length and slot presence. -/
private theorem vacant_map {Material Value : Type} (interpret : Material → Value)
    (entry : RefinedRatchet Send Receive Material) (first skipped : Std.U8) :
    future_receive_destinations_are_vacant (mapRefined interpret entry) first skipped =
      future_receive_destinations_are_vacant entry first skipped := by
  simp only [future_receive_destinations_are_vacant, ↓empty_slots_map]
  rfl

/-- Source admission, rejection and initial request commute with arbitrary material interpretation. -/
theorem begin_map {Material Value Context : Type} (interpret : Material → Value)
    (kernel : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) :
    beginReceive (mapRefined interpret kernel) target context =
      mapEffect interpret <$> beginReceive kernel target context := by
  simp only [beginReceive, ↓prepare_cached_map, ↓vacant_map, map_bind, bind_map_left,
    rejected, empty_material_map interpret, mapRefined]
  congr 1
  funext plan
  cases sequence : plan.sequence
  · simp only [rust_map_ok, mapEffect, mapRefined]
  · rename_i target
    by_cases derived : plan.derivations = 0#u64
    · simp only [derived, ite_true, map_bind]
      congr 1
      funext prepared
      cases prepared <;> simp only [rust_map_ok, mapEffect, mapOpening, mapPrepared, mapRefined]
    · simp only [derived, ite_false]
      cases hs : plan.derivations - 1#u64 with
      | ok skipped =>
        simp only [bind_tc_ok, lift, ratchet.control.capacity_eq_ok]
        split_ifs
        · rfl
        · rfl
        · obtain ⟨found, he⟩ := ratchet.control.evict_oldest_receive_keys_ok kernel.control
            (UScalar.cast UScalarTy.U8 plan.evictions)
          simp only [he, bind_tc_ok]
          cases found with
          | none => rfl
          | some eviction =>
            obtain ⟨b, hv⟩ := future_receive_destinations_are_vacant_ok kernel eviction.kept
              (UScalar.cast UScalarTy.U8 skipped)
            simp only [hv, bind_tc_ok]
            cases b <;> rfl
      | fail e => rfl
      | div => rfl

/-- Exact source normalization commutes with any material interpretation. -/
theorem normalResume_map {Material Value Context : Type} (interpret : Material → Value)
    (pending : Kdf Send Receive Material Context) (reply : Receive × Material) :
    normalResume (mapKdf interpret pending) (reply.1, interpret reply.2) =
      mapEffect interpret (normalResume pending reply) := by
  apply RustM.ok.inj
  rw [← normalResume_exact]
  have mapped := resume_map interpret pending (ok reply)
  simpa only [rust_map_ok, normalResume_exact] using mapped

theorem normalBegin_map {Material Value Context : Type} (interpret : Material → Value)
    (entry : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) :
    normalBegin (mapRefined interpret entry) target context =
      mapEffect interpret (normalBegin entry target context) := by
  apply RustM.ok.inj
  rw [← normalBegin_exact]
  simpa only [normalBegin_exact, rust_map_ok] using begin_map interpret entry target context

theorem normalFinish_map {Material Value Context Plaintext : Type} (interpret : Material → Value)
    (pending : Opening Send Receive Material Context) (reply : core.option.Option Plaintext) :
    normalFinish (mapOpening interpret pending) reply =
      (mapRefined interpret (normalFinish pending reply).1, (normalFinish pending reply).2) := by
  apply RustM.ok.inj
  rw [← normalFinish_exact]
  simpa only [normalFinish_exact, rust_map_ok] using finish_map interpret pending reply

/-- Compatible private callbacks preserve the complete finite source program in any lawful stateful monad. -/
theorem program_map {Material Value Context Plaintext : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (interpret : Material → Value)
    (labels : QueryImpl (ReceiveSpec Send Receive Material Context Plaintext) m)
    (values : QueryImpl (ReceiveSpec Send Receive Value Context Plaintext) m)
    (kdf : ∀ request, values (.inl request) =
      (fun reply => (reply.1, interpret reply.2)) <$> labels (.inl request))
    (opening : ∀ pending, values (.inr (mapOpening interpret pending)) = labels (.inr pending))
    (effect : Effect Send Receive Material Context) :
    simulateQ values (program (mapEffect interpret effect)) =
      (fun result => (mapRefined interpret result.1, result.2)) <$> simulateQ labels (program effect) := by
  generalize hdepth : effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect with
  | h depth ih =>
    cases effect with
    | rejected entry context => simp only [mapEffect, program, simulateQ_pure, map_pure]
    | openRequested pending =>
      simp only [mapEffect, program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
        opening, map_bind, map_pure, normalFinish_map]
      rfl
    | kdfRequested pending =>
      simp only [mapEffect, program, simulateQ_bind, simulateQ_spec_query, mapKdf, kdf,
        map_bind]
      dsimp only [OracleSpec.Range, ReceiveSpec, OracleSpec.add_def, Sum.elim_inl, OracleSpec.ofFn]
      rw [_root_.bind_map_left]
      apply bind_congr
      intro reply
      change simulateQ values (program (normalResume (mapKdf interpret pending) (reply.1, interpret reply.2))) = _
      rw [normalResume_map]
      exact ih _ (hdepth ▸ normalResume_rank pending reply) _ rfl

/-- Initial admission followed by every adaptive callback retains the full interpreted result and state. -/
theorem execute_map {Material Value Context Plaintext : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (interpret : Material → Value)
    (labels : QueryImpl (ReceiveSpec Send Receive Material Context Plaintext) m)
    (values : QueryImpl (ReceiveSpec Send Receive Value Context Plaintext) m)
    (kdf : ∀ request, values (.inl request) =
      (fun reply => (reply.1, interpret reply.2)) <$> labels (.inl request))
    (opening : ∀ pending, values (.inr (mapOpening interpret pending)) = labels (.inr pending))
    (entry : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) :
    simulateQ values (execute (mapRefined interpret entry) target context) =
      (fun result => (mapRefined interpret result.1, result.2)) <$>
        simulateQ labels (execute entry target context) := by
  simpa only [execute, normalBegin_map] using program_map interpret labels values kdf opening
    (normalBegin entry target context)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.mapKdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.mapKdf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.mapEffect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.mapEffect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.resume_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.resume_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.begin_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.begin_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.normalResume_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.normalResume_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.normalBegin_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.normalBegin_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.normalFinish_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.normalFinish_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.program_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.program_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.execute_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.execute_map

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.resume_map includes [BeaconcryptCore.Computational.RawCtxMaterialInterpretation.pending_valid_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.execute_map includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.program_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelReceive.begin_map, BeaconcryptCore.Computational.RawCtxChainReceive.execute]

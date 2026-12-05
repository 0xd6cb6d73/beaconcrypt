-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkAccept

/-! Actual first-record preparation and callbacks retain the full Word, shared hash cache, chronological markers and typed installation state at every starting state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Reader Response : Type}
variable {base : OracleSpec I}

/-- The original marker and optional native KDF charge change state without a query. -/
theorem record_kind_cost (kind : RegistrationWorldAgreement.RecordCall) (charge : Bool)
    (before : StateH n source P KemSK) :
    ((recordKindH kind charge).run before).IsTotalQueryBound 0 := by
  unfold recordKindH
  apply native_work_cost _ 0 _ before
  intro state
  trivial

/-- Initial preparation retains BOTH opaque chains and its actual single selected or known cell step. -/
theorem birth_cost (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (rootHandle : CellService.Handle) : (prepareBirthH kdf beacon rootHandle).IsTotalQueryBound 1 := by
  cases found : initialChainsH kdf rootHandle with
  | none => simp only [prepareBirthH, found]; trivial
  | some pair =>
    rcases pair with ⟨first, second⟩
    simpa only [prepareBirthH, found, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using chain_step_cost first

/-- The real Server schedule preserves its original two markers and exactly one cell step. -/
theorem server_schedule_cost (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Spec KernelH).Domain)
    (before : StateH n source P KemSK) :
    ((serverScheduleH kdf query).run before).IsTotalQueryBound 1 := by
  unfold serverScheduleH
  simpa only [Nat.zero_add] using hm_bind_cost _ _ 0 1
    (fun state => record_kind_cost .initialKdf false state)
    (fun _ current => by
      apply (hm_bind_cost _ _ 0 1 (fun state => record_kind_cost .ratchetKdf true state) ?_ current).mono (by omega)
      intro _ reached
      apply (hm_bind_cost _ _ 0 1 (fun state => by trivial) ?_ reached).mono (by omega)
      intro rootHandle afterRoot
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      apply (isTotalQueryBound_bind (n₁ := 1) (n₂ := 0) (birth_cost kdf false rootHandle) ?_).mono (by omega)
      intro born
      cases born <;> trivial) before

/-- Actual native primitives retain the shared cache; only a real hash miss spends its64 coins. -/
theorem primitive_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : StateH n source P KemSK) :
    ((primitiveH setup codec query).run before).IsTotalQueryBound 64 := by
  unfold primitiveH
  apply world_work_cost _ 64 _ before
  intro state
  have bounded := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.native_draws
    setup codec query state.primitive
  have fee : 64 * (if RawCtxMixedOwner.callKind query = .hash then 1 else 0) ≤ 64 := by split <;> omega
  simpa only [StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using coins_cost _ 64 (bounded.mono fee)

/-- Shared record/authentication hashing uses the actual same World cache. -/
theorem shared_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (query : MldsaSharedNative.Spec.Domain) (before : StateH n source P KemSK) :
    ((sharedH setup codec query).run before).IsTotalQueryBound 64 := by
  cases query with
  | inl query =>
    exact world_work_cost (effectsH (.inr (.hash query.2))) 64
      (fun state => effects_cost _ state) before
  | inr query => exact primitive_cost setup codec query before

private theorem record_callback_queries (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    (RegistrationRecordPrimitives.callbacks kdf query).IsTotalQueryBound 1 := by
  cases query
  case write request =>
    cases request with
    | Raw parts => trivial
    | Frame parts sequence sender =>
      simp only [RegistrationRecordPrimitives.callbacks]
      apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
      · exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
      · intro reply
        trivial
  all_goals simp only [RegistrationRecordPrimitives.callbacks]
  all_goals first
    | trivial
    | apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
      · exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
      · intro reply
        trivial

/-- Every actual record callback keeps its reached primitive reply and subsequent marker. -/
theorem record_callback_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (query : RegistrationRecordPrimitives.Spec.Domain) (before : StateH n source P KemSK) :
    ((recordCallbacksH setup codec query).run before).IsTotalQueryBound 64 := by
  unfold recordCallbacksH
  apply (hm_bind_cost _ _ (1 * 64) 0
    (fun state => state_program_cost (sharedH setup codec) _ 1 64
      (record_callback_queries setup.source query) (fun request current => shared_cost setup codec request current) state)
    (fun reply state => by
      simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using
        record_kind_cost (RegistrationWorldAgreement.recordCall query) false state) before).mono (by omega)

/-- Commitment hashing retains the original digest, erased transcript and complete reached Word. -/
theorem record_hash_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (erased transcript : commitment.CommitmentTranscript)
    (before : StateH n source P KemSK) :
    ((recordHashH setup codec erased transcript).run before).IsTotalQueryBound 64 := by
  simpa only [recordHashH, StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
    IsTotalQueryBound, isQueryBound_map_iff] using record_callback_cost setup codec (.hash transcript) before

/-- Actual typed Server installation keeps its internal administrative charge and all vacancy guards. -/
theorem install_server_cost (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
    (before : StateH n source P KemSK) :
    ((installKernelH keyId binding kernel).run before).IsTotalQueryBound 0 := by
  unfold installKernelH
  apply world_work_cost _ 0 _ before
  intro state
  trivial

/-- The original AD hash has the same actual shared-ROM allowance. -/
theorem ad_hash_cost (request : registration.HashRequest) (before : StateH n source P KemSK) :
    ((adHashH request).run before).IsTotalQueryBound 64 := by
  simpa only [adHashH, StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
    IsTotalQueryBound, isQueryBound_map_iff] using
    world_work_cost (effectsH (.inr (.hash (RegistrationInputs.hashBytes request)))) 64
      (fun state => effects_cost _ state) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_kind_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_kind_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.birth_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.birth_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_schedule_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_schedule_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.shared_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.shared_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_callback_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_callback_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_hash_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_hash_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.install_server_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.install_server_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ad_hash_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ad_hash_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_kind_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.native_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.birth_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.chain_step_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_schedule_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.birth_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_kind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coins_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.shared_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_callback_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.shared_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_kind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_hash_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_callback_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.install_server_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ad_hash_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_work_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_cost]

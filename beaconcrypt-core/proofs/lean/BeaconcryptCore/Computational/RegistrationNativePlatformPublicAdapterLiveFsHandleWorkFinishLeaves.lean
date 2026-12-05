-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkFinishLayers
import BeaconcryptCore.Computational.RegistrationNativeRecordJournal

/-! Concrete Finish prefix, phase and installation costs retain every owner/state/refusal branch. Actual response syntax and World-only scope are discharged internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

open CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Value : Type} {base : OracleSpec I}

private theorem response_begin_queries (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket) :
    (RegistrationResponseExecutor.begin pending packet).IsTotalQueryBound 3 := by
  unfold RegistrationResponseExecutor.begin RegistrationResponseExecutor.continueRejected
    RegistrationAuthenticationExecutor.continueWith
  repeat' (
    try dsimp only
    first
      | trivial
      | split
      | (rw [isTotalQueryBound_query_bind_iff]
         refine ⟨by decide, ?_⟩
         intro reply))

private theorem authentication_queries (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH) :
    (((RegistrationNativeBeaconFrontend.authentication (n := n) setup source query).run owners).run env).IsTotalQueryBound 1 := by
  cases query with
  | hash request =>
    simp only [RegistrationNativeBeaconFrontend.authentication, RegistrationNativeBeaconFrontend.hash,
      RegistrationNativeBeaconFrontend.effect, StateT.run_lift,
      bind_pure_comp, StateT.run_map, Functor.map_map, IsTotalQueryBound, isQueryBound_map_iff]
    exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
  | mldsa request => trivial
  | ed25519 request => trivial

private theorem preparation_queries (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n) setup index pending aborted packet
      (source := source)).run owners).run env).IsTotalQueryBound 3 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
    RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify,
    pure_bind]
  exact (nested_program_cost (RegistrationNativeBeaconFrontend.authentication (n := n) setup source) _ 3 1
    (response_begin_queries pending _) (fun query current environment => authentication_queries (n := n) setup query current environment)
    _ env).mono (by omega)

/-- The actual phase update changes local owners without any CellSpec or coin query. -/
theorem beacon_phase_cost (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconPhaseH index phase).run owners).run env).run before).IsTotalQueryBound 0 := by
  unfold beaconPhaseH
  exact frontend_observed_cost _ _ 0 (fun current environment => by trivial) owners env before

/-- Actual physical rejection keeps the original advanceOwner/abort and current-only World mask. -/
theorem beacon_rejected_cost (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconRejectedH owner reply).run owners).run env).run before).IsTotalQueryBound 64 := by
  unfold beaconRejectedH
  apply frontend_observed_cost _ _ 1 _ owners env before
  intro current environment
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected,
    RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect,
    bind_pure_comp, IsTotalQueryBound]
  exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)

/-- The pre-verification stored-phase write-back makes no oracle query. -/
private theorem beacon_restored_cost (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconRestoredH index owner reply).run owners).run env).run before).IsTotalQueryBound 64 := by
  unfold beaconRestoredH
  apply frontend_observed_cost _ _ 1 _ owners env before
  intro current environment
  trivial

private theorem prepare_choice_budget (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((prepareChoiceH index owner oneTime reply).run owners).run env).run before).IsTotalQueryBound 64 := by
  cases reply with
  | fail error | div =>
    simpa only [prepareChoiceH, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using
      beacon_rejected_cost owner _ owners env before
  | ok value => cases value with
    | Err failure => cases failure with
      | Rejected _ =>
        simpa only [prepareChoiceH, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using
          beacon_restored_cost index owner _ owners env before
      | Aborted _ =>
        simpa only [prepareChoiceH, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using
          beacon_rejected_cost owner _ owners env before
    | Ok authenticated => trivial

/-- Every actual preparation state retains local terminal movement before three-call response authentication and rejection. -/
theorem finish_prepare_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((prepareFinishH setup index packet).run owners).run env).run before).IsTotalQueryBound 256 := by
  unfold prepareFinishH
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => trivial
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => trivial
    | initSent pending oneTime =>
      dsimp only
      cases terminal : pending.aborted_state with
      | fail error => trivial
      | div => trivial
      | ok aborted =>
        dsimp only
        unfold prepareActiveH
        exact bm_bind_cost _ _ 192 64
          (fun current environment state => frontend_observed_cost _ _ 3
            (fun next localEnv => preparation_queries (n := n) setup index pending aborted packet next localEnv)
            current environment state)
          (fun reply current environment state => prepare_choice_budget index owner oneTime reply current environment state)
          owners env before

/-- Typed Beacon installation preserves real guards/admin charge and the current mask, without an oracle query. -/
theorem beacon_install_kernel_cost (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (before : StateH n source P KemSK) :
    ((beaconInstallKernelH owner shell kernel).run before).IsTotalQueryBound 0 := by
  unfold beaconInstallKernelH
  exact finish_native_cost _ 0 (fun state => world_work_cost _ 0 (fun world => by trivial) state) before

/-- Application copy, typed install and either real phase publication or physical abort retain every actual outcome. -/
theorem beacon_install_cost (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconInstallH index owner completed).run owners).run env).run before).IsTotalQueryBound 64 := by
  unfold beaconInstallH
  split
  · trivial
  · trivial
  · apply (bm_bind_cost _ _ 0 64
      (fun current environment state => bm_base_cost _ 0
        (fun observed => lift_observed_cost _ 0 (fun word => beacon_install_kernel_cost _ _ _ word) observed)
        current environment state) _ owners env before).mono (by omega)
    intro installed current environment reached
    split
    · simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map,
        IsTotalQueryBound, isQueryBound_map_iff] using
        (beacon_phase_cost index _ current environment reached).mono (by decide)
    · exact beacon_rejected_cost owner _ current environment reached

private theorem source_shared_budget (kdfSource : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : MldsaSharedNative.Spec.Domain)
    (before : RawCtxSharedPrimitive.SharedState Unit) :
    ((MldsaSharedSource.implementation kdfSource writer query).run before).IsTotalQueryBound 64 := by
  cases query with
  | inl query =>
    simpa only [MldsaSharedSource.implementation, MldsaSharedNative.primitives,
      MldsaSharedNative.authentication, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
      CtxComputationalSecurity.ctxRandomOracle_total_query_bound query before.2
  | inr query =>
    simpa only [MldsaSharedSource.implementation, MldsaSharedNative.primitives,
      simulateQ_spec_query, Nat.zero_mul, Nat.mul_one, Nat.zero_add] using
      RawCtxMixedShared.shared_uniform kdfSource.crypto writer (RawCtxSourceHkdf.kdfImpl kdfSource) 0
        (fun request state => RawCtxSourceHkdf.kdf_uniform kdfSource request state)
        (liftM (RawCtxMixedOwner.NativeSpec.query query)) 1 1
        (by simp [IsQueryBoundP, isQueryBound_query_iff])
        (by simp [IsQueryBoundP, isQueryBound_query_iff]) before

private theorem source_record_queries (kdfSource : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    (RegistrationRecordPrimitives.callbacks kdfSource query).IsTotalQueryBound 1 := by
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

private theorem source_record_budget (kdfSource : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : RegistrationRecordPrimitives.Spec.Domain)
    (before : RawCtxSharedPrimitive.SharedState Unit) :
    ((RegistrationRecordPrimitives.implementation kdfSource writer query).run before).IsTotalQueryBound 64 := by
  unfold RegistrationRecordPrimitives.implementation QueryImpl.compose
  exact (state_program_cost _ _ 1 64 (source_record_queries kdfSource query)
    (fun request state => source_shared_budget kdfSource writer request state) before).mono (by omega)

private theorem source_coins_budget (work : ProbComp Value) (cap : Nat)
    (bounded : work.IsTotalQueryBound cap) :
    (RegistrationNativeAgreementJournal.coins (n := n) (KemSK := KemSK) work).IsTotalQueryBound cap := by
  exact bounded.simulateQ_of_step (fun query => by
    simp [IsTotalQueryBound, isQueryBound_query_iff])

private theorem record_core_budget (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRecordPrimitives.Spec.Domain) :
    (RegistrationNativeRecordJournal.core (n := n) setup wire query).IsTotalQueryBound 64 := by
  cases query with
  | adHash request =>
    unfold RegistrationNativeRecordJournal.core
    apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 63)
    · exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
    · intro reply
      trivial
  | hash request =>
    unfold RegistrationNativeRecordJournal.core
    apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 63)
    · exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
    · intro reply
      trivial
  | rootKdf request | initialKdf request | ratchetKdf request | «seal» request | write request | openAead request =>
    apply source_coins_budget _ 64
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      source_record_budget setup.source wire.frameWrite _ ((), ∅)

private theorem frontend_record_budget (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRecordPrimitives.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH) :
    (((RegistrationNativeBeaconFrontend.record (n := n) setup wire query).run owners).run env).IsTotalQueryBound 64 := by
  rw [RegistrationNativeRecordJournal.record_eq, RegistrationNativeRecordJournal.core_lift]
  change (((RegistrationNativeRecordJournal.logged (RegistrationNativeRecordJournal.core setup wire) query).run owners).run env).IsTotalQueryBound 64
  rw [RegistrationNativeRecordJournal.logged_run]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using record_core_budget setup wire query

/-- Every real Beacon record callback retains its PRE marker, functional source operations and actual shared hash. -/
theorem beacon_record_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRecordPrimitives.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconRecordsH setup wire query).run owners).run env).run before).IsTotalQueryBound 4096 := by
  unfold beaconRecordsH
  exact frontend_observed_cost _ _ 64
    (fun current environment => frontend_record_budget setup wire query current environment) owners env before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_phase_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_phase_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_rejected_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_rejected_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_prepare_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_prepare_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_kernel_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_kernel_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_record_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_record_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_phase_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_observed_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_rejected_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_observed_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_prepare_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_observed_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_bind_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_rejected_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_kernel_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_native_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_bind_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_base_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_install_kernel_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_phase_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_rejected_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_record_cost includes [
  BeaconcryptCore.Computational.RawCtxMixedShared.shared_uniform,
  BeaconcryptCore.Computational.RawCtxSourceHkdf.kdf_uniform,
  BeaconcryptCore.Computational.RegistrationNativeRecordJournal.record_eq,
  BeaconcryptCore.Computational.RegistrationNativeRecordJournal.core_lift,
  BeaconcryptCore.Computational.RegistrationNativeRecordJournal.logged_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_observed_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_prepare_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_record_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

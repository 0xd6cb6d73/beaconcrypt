-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBuildFrontend

/-! Actual detached Beacon leaves keep owners, environment, observations and the complete changing Word. Physical abort and typed installation retain their real administrative effects; authentication retains its original response controller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface (BeaconShell)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private theorem beacon_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Complete three-layer state reassociation transfers an internally supplied all-state syntax bound without dropping any returned state. -/
theorem triple_state_class_bound {ι κ X S T U : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (p : spec.Domain → Prop) [DecidablePred p] (q : target.Domain → Prop) [DecidablePred q]
    (impl : QueryImpl spec (StateT S (StateT T (StateT U (OracleComp target)))))
    (work : OracleComp spec X) (count cost : Nat) (bounded : work.IsQueryBoundP p count)
    (steps : ∀ query first second third, ((((impl query).run first).run second).run third).IsQueryBoundP q
      (if p query then cost else 0)) (first : S) (second : T) (third : U) :
    ((((simulateQ impl work).run first).run second).run third).IsQueryBoundP q (count * cost) := by
  have flatSteps : ∀ query (before : S × T) after,
      ((((impl.flattenStateT query).run before).run after)).IsQueryBoundP q
        (if p query then cost else 0) := by
    intro query before after
    simpa only [QueryImpl.flattenStateT, StateT.mk, StateT.run, beacon_map_apply, isQueryBoundP_map_iff] using
      steps query before.1 before.2 after
  have boundedFlat := nested_state_class_bound p q impl.flattenStateT work count cost bounded flatSteps (first, second) third
  simpa only [simulateQ_flattenStateT_run, StateT.run_map, beacon_map_apply, bind_pure_comp, isQueryBoundP_map_iff] using boundedFlat

/-- The original detached phase update changes the actual stored owner at zero CTX cost. -/
theorem finish_phase_class (kind : QueryClass) (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.phaseBase index phase).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  exact isQueryBoundP_pure _ _ _

/-- Actual physical rejection performs the original charged abort and current-only mask, with no CTX request. -/
theorem finish_rejected_class (kind : QueryClass) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.rejectedBase owner reply).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  simpa only [Component.BeaconFinish.rejectedBase, StateT.run, isQueryBoundP_map_iff, worldHash, ite_false] using
    world_class_bound kind (.inr (.advanceOwner owner.worldOwner .aborted)) before.2

/-- The actual typed Beacon install retains its one admin charge and guard outcomes, adding no CTX query. -/
theorem finish_install_class (kind : QueryClass) (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.beaconInstallBase owner shell kernel).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold Component.BeaconFinish.beaconInstallBase Component.BeaconFinish.beaconInstallWord
  simp only [StateT.run, map_pure]
  exact isQueryBoundP_pure _ _ _

/-- Each actual response-authentication query keeps all detached states and only an entered hash consumes a CTX class. -/
theorem finish_authentication_class {I : Type} {base : OracleSpec I}
    (kind : QueryClass) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.authentication setup query).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (match kind, query with | .hash, .hash _ => 1 | _, _ => 0) := by
  cases query with
  | hash request =>
    have raw := world_class_bound kind (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))) before.2
    cases kind <;> simpa only [Component.BeaconFinish.authentication, StateT.run, isQueryBoundP_map_iff, worldHash, ite_true] using raw
  | mldsa request => exact isQueryBoundP_pure _ _ _
  | ed25519 request => exact isQueryBoundP_pure _ _ _

private theorem response_result_total {Input : Type}
    (result : RustM (core.result.Result Input registration.RejectedResponse))
    (next : Input → OracleComp RegistrationAuthenticationExecutor.Spec (RustM RegistrationResponseExecutor.ResponseResult))
    (count : Nat) (bounded : ∀ value, (next value).IsQueryBoundP (fun _ => True) count) :
    (RegistrationResponseExecutor.continueRejected result next).IsQueryBoundP (fun _ => True) count := by
  cases result with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | Err aborted => exact isQueryBoundP_pure _ _ _
    | Ok value => exact bounded value

private theorem response_request_total {Input : Type} (result : RustM Input)
    (next : Input → OracleComp RegistrationAuthenticationExecutor.Spec (RustM RegistrationResponseExecutor.ResponseResult))
    (count : Nat) (bounded : ∀ value, (next value).IsQueryBoundP (fun _ => True) count) :
    (RegistrationAuthenticationExecutor.continueWith result next).IsQueryBoundP (fun _ => True) count := by
  cases result with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok value => exact bounded value

private theorem response_program_total (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket) :
    (RegistrationResponseExecutor.begin pending packet).IsQueryBoundP (fun _ => True) 3 := by
  unfold RegistrationResponseExecutor.begin
  apply response_result_total
  intro hashState
  apply response_request_total
  intro hashRequest
  refine isQueryBoundP_bind (n := 1) (m := 2) (by simp [isQueryBoundP_query_iff]) ?_
  intro digest _supported
  apply response_result_total
  intro verification
  apply response_request_total
  intro request
  refine isQueryBoundP_bind (n := 1) (m := 1) (by simp [isQueryBoundP_query_iff]) ?_
  intro verified _supported
  apply response_result_total
  intro adState
  apply response_request_total
  intro adRequest
  exact isQueryBoundP_bind (n := 1) (m := 0) (by simp [isQueryBoundP_query_iff])
    (fun _ _ => isQueryBoundP_pure _ _ _)

/-- The literal hash/ML-DSA/AD controller enters at most three interfaces; its actual hashes are conservatively bounded by three. -/
theorem finish_response_class {I : Type} {base : OracleSpec I}
    (kind : QueryClass) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((simulateQ (Component.BeaconFinish.authentication setup) (RegistrationResponseExecutor.begin pending packet)).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 3 | _ => 0) := by
  cases kind with
  | hash =>
    exact triple_state_class_bound (fun _ => True) (servicePredicate .hash)
      (Component.BeaconFinish.authentication setup) _ 3 1 (response_program_total pending packet)
      (fun query current localEnv actual => by
        apply (finish_authentication_class .hash setup query current localEnv actual).mono
        cases query <;> simp) owners environment before
  | «seal» =>
    exact triple_state_class_bound (fun _ => True) (servicePredicate .seal)
      (Component.BeaconFinish.authentication setup) _ 3 0 (response_program_total pending packet)
      (fun query current localEnv actual => by
        simpa only [ite_true] using finish_authentication_class .seal setup query current localEnv actual)
      owners environment before
  | raw =>
    exact triple_state_class_bound (fun _ => True) (servicePredicate .raw)
      (Component.BeaconFinish.authentication setup) _ 3 0 (response_program_total pending packet)
      (fun query current localEnv actual => by
        simpa only [ite_true] using finish_authentication_class .raw setup query current localEnv actual)
      owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.triple_state_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.triple_state_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_phase_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_phase_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_rejected_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_rejected_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_authentication_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_authentication_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_response_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_response_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.triple_state_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.nested_state_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_rejected_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_authentication_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_response_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.triple_state_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_authentication_class]

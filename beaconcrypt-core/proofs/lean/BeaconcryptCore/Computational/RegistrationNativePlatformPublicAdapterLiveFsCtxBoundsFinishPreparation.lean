-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsFinishLeaves

/-! Literal Beacon preparation threads the same reached owners, environment and observed Word through terminal phase, authentication and physical refusal. Missing owners, every lifecycle phase and every Rust result remain part of the computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- Complete reply and all three reached state layers remain attached across adaptive bind composition. -/
theorem triple_bind_class_bound {ι X Y S T U : Type} {spec : OracleSpec ι}
    (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (work : StateT S (StateT T (StateT U (OracleComp spec))) X)
    (next : X → StateT S (StateT T (StateT U (OracleComp spec))) Y) (first rest : Nat)
    (bounded : ∀ s t u, (((work.run s).run t).run u).IsQueryBoundP predicate first)
    (continued : ∀ value s t u, ((((next value).run s).run t).run u).IsQueryBoundP predicate rest)
    (s : S) (t : T) (u : U) :
    (((((work >>= next).run s).run t).run u)).IsQueryBoundP predicate (first + rest) := by
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (bounded s t u) ?_
  intro actual _supported
  exact continued actual.1.1.1 actual.1.1.2 actual.1.2 actual.2

/-- Preparation makes its terminal local phase update before running the same packet's literal authentication. -/
theorem finish_prepare_authentication_class (kind : QueryClass) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.prepareAuthentication setup index pending aborted packet).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 3 | _ => 0) := by
  unfold Component.BeaconFinish.prepareAuthentication
  simpa only [Nat.zero_add] using triple_bind_class_bound (servicePredicate kind) _ _ 0
    (match kind with | .hash => 3 | _ => 0)
    (finish_phase_class kind index (.aborted aborted))
    (fun _ current localEnv actual => finish_response_class kind setup pending _ current localEnv actual)
    owners environment before

/-- Every failure, divergence or post-verification abort performs the original physical abort, a pre-verification rejection only writes the stored phase back, and success keeps its saved owner/scalar, all at zero CTX cost. -/
theorem finish_prepare_choice_class (kind : QueryClass) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.prepareChoice index owner oneTime reply).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  cases reply with
  | fail error =>
    simpa only [Component.BeaconFinish.prepareChoice, StateT.run_map, isQueryBoundP_map_iff] using
      finish_rejected_class kind owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before
  | div =>
    simpa only [Component.BeaconFinish.prepareChoice, StateT.run_map, isQueryBoundP_map_iff] using
      finish_rejected_class kind owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before
  | ok result => cases result with
    | Err failure => cases failure with
      | Rejected _ =>
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, isQueryBoundP_map_iff]
        exact isQueryBoundP_pure _ _ _
      | Aborted _ =>
        simpa only [Component.BeaconFinish.prepareChoice, StateT.run_map, isQueryBoundP_map_iff] using
          finish_rejected_class kind owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before
    | Ok authenticated => exact isQueryBoundP_pure _ _ _

/-- The actual authentication result continues at its own complete reached state. -/
theorem finish_prepare_active_class (kind : QueryClass) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 3 | _ => 0) := by
  unfold Component.BeaconFinish.prepareActive
  simpa only [Nat.add_zero] using triple_bind_class_bound (servicePredicate kind) _ _
    (match kind with | .hash => 3 | _ => 0) 0
    (finish_prepare_authentication_class kind setup index pending aborted packet)
    (fun reply => finish_prepare_choice_class kind index owner oneTime reply) owners environment before

/-- Whole original preparation covers every absent owner, lifecycle, aborted-state and packet result with no caller admission premise. -/
theorem finish_prepare_class (kind : QueryClass) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 3 | _ => 0) := by
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind]
  cases owners[index]? with
  | none =>
    dsimp only
    exact isQueryBoundP_pure _ _ _
  | some owner =>
    dsimp only
    cases owner.phase with
    | fresh => exact isQueryBoundP_pure _ _ _
    | freshWithCoins coins => exact isQueryBoundP_pure _ _ _
    | established completed => exact isQueryBoundP_pure _ _ _
    | aborted previous => exact isQueryBoundP_pure _ _ _
    | initSent pending oneTime =>
      dsimp only
      cases pending.aborted_state with
      | fail error => exact isQueryBoundP_pure _ _ _
      | div => exact isQueryBoundP_pure _ _ _
      | ok aborted => exact finish_prepare_active_class kind setup index owner oneTime pending aborted packet owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.triple_bind_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.triple_bind_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_authentication_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_authentication_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_choice_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_choice_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_active_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_active_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_authentication_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_phase_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_response_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_active_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_authentication_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_choice_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_active_class]

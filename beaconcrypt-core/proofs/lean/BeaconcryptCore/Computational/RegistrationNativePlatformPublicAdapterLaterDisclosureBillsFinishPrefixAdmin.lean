-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsEffectTransport
/-! The actual stored-owner response authentication frontend emits no administrative World request. Both transcript hashes remain World hash capabilities, and the actual ML/Ed verification and local owner updates are pure. Complete stored-owner preparation retains its possible rejected-response abort and is bounded by one administrative request. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
attribute [local irreducible] RegistrationResponseExecutor.begin

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (state : S) :
    (pure value : StateT S m X) state = pure (value, state) := rfl
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (state : S) :
    (observe <$> work) state = Prod.map observe id <$> work state := StateT.run_map observe work state
private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (state : S) :
    (work >>= next) state = work state >>= fun result => next result.1 result.2 := rfl
private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (state : S) : (StateT.lift work : StateT S m X) state = (fun value => (value, state)) <$> work := by
  simp only [StateT.lift, bind_pure_comp]

/-- The actual stored-owner response authentication makes no administrative World request, for every pending response, verification result and incoming two-state frontend. -/
private theorem response_frontend_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup source)
      (RegistrationResponseExecutor.begin pending packet)).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 0 := by
  let impl := (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup source).flattenStateT
  have bounded := (isQueryBoundP_false (RegistrationResponseExecutor.begin pending packet) 0).simulateQ_run_of_step
    (impl := impl) (q := TrustedEffect (n := n) (KemSK := KemSK) .administrative)
    (fun _ impossible => impossible.elim)
    (fun query _ state => by
      cases query with
      | hash request =>
        simp only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run,
          RegistrationNativeBeaconFrontend.authentication, RegistrationNativeBeaconFrontend.hash,
          RegistrationNativeBeaconFrontend.effect, bind_apply, pure_apply, lift_apply, map_apply, bind_pure_comp, isQueryBoundP_map_iff]
        simp [TrustedEffect, PqxdhRecordLiftInterface.effectKind, isQueryBoundP_query_iff]
      | mldsa request | ed25519 request =>
        simp only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run,
          RegistrationNativeBeaconFrontend.authentication, pure_apply, map_pure]
        trivial) (owners, environment)
  dsimp only [impl] at bounded
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] at bounded
  exact bounded

/-- Moving the owner phase to Aborted is local; the mandatory source response frontend has zero administrative World request cost. -/
private theorem prepare_frontend_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
      (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
      setup index pending aborted packet).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
    RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify, pure_bind]
  exact response_frontend_admin setup pending _ _ environment

private theorem rejected_frontend_admin {X : Type} (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : X) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) owner reply).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 1 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected,
    RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect,
    StateT.run_lift, StateT.run_pure, bind_pure_comp, TrustedEffect, PqxdhRecordLiftInterface.effectKind]

/-- A pre-verification rejection (c5ed42a8) only writes back the stored phase, so it makes no World request. -/
private theorem restored_frontend_admin {X : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : X) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) index owner reply).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 1 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored, RegistrationNativeBeaconFrontend.updatePhase,
    seqRight_eq_bind]

private theorem choice_tail_admin {P : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail
      (n := n) (KemSK := KemSK) (P := P) index owner oneTime reply).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 1 := by
  cases reply with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
        StateT.run_map, isQueryBoundP_map_iff]
      exact frontend_effect .administrative none _ _ 1 (rejected_frontend_admin owner _) before
  | ok outcome => cases outcome with
    | Err error => cases error with
      | Rejected _ =>
          simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
            StateT.run_map, isQueryBoundP_map_iff]
          exact frontend_effect .administrative none _ _ 1 (restored_frontend_admin index owner _) before
      | Aborted _ =>
          simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
            StateT.run_map, isQueryBoundP_map_iff]
          exact frontend_effect .administrative none _ _ 1 (rejected_frontend_admin owner _) before
    | Ok authenticated => exact isQueryBoundP_pure _ _ _

/-- The actual active Finish preparation and every rejected-response abort have at most one administrative World request. -/
private theorem active_tail_admin {P : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
      (n := n) (P := P) setup index owner oneTime pending aborted packet).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 1 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
  simp only [StateT.run_bind]
  apply isQueryBoundP_bind (n := 0) (m := 1)
  · exact frontend_effect .administrative none _ _ 0 (prepare_frontend_admin setup index pending aborted packet) before
  · intro result _
    exact choice_tail_admin index owner oneTime result.1 result.2

/-- Complete actual stored-owner Finish preparation has at most one administrative World request on every missing owner, wrong phase, moved-state failure and response outcome. -/
theorem prepare_tail_admin {P : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
      (n := n) (mlSource := source) (P := P) setup index packet).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 1 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases found : before.beacons[index]? with
  | none => exact isQueryBoundP_pure _ _ _
  | some owner =>
      simp only
      cases phase : owner.phase with
      | fresh | freshWithCoins scalar | aborted aborted | established established => simp only [StateT.run_pure]; trivial
      | initSent pending oneTime =>
          simp only
          cases result : pending.aborted_state with
          | fail error | div => simp only [StateT.run_pure]; trivial
          | ok aborted => exact active_tail_admin setup index owner oneTime pending aborted packet before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_tail_admin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_tail_admin

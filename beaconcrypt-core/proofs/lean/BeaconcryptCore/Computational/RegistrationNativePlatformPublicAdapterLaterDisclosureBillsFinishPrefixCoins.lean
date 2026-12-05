-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsResponseCoins
/-! Actual stored-owner Finish preparation has no operational coin draw. Mandatory response hashes and rejected-response administrative aborts retain their original requests and source states. -/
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
/-- Moving the owner phase to Aborted is local; the mandatory source response frontend has zero operational coin cost. -/
theorem prepare_frontend_coins (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
      (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
      setup index pending aborted packet).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .coin) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
    RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify, pure_bind]
  exact response_frontend_coins setup pending _ _ environment

private theorem rejected_frontend_coins {X : Type} (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : X) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) owner reply).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .coin) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected,
    RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect,
    StateT.run_lift, StateT.run_pure, bind_pure_comp, TrustedEffect, PqxdhRecordLiftInterface.effectKind]

/-- A pre-verification rejection (c5ed42a8) only writes back the stored phase, so it makes no World request. -/
private theorem restored_frontend_coins {X : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : X) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) index owner reply).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .coin) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored, RegistrationNativeBeaconFrontend.updatePhase,
    seqRight_eq_bind]

private theorem choice_tail_coins {P : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail
      (n := n) (KemSK := KemSK) (P := P) index owner oneTime reply).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 := by
  cases reply with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
        StateT.run_map, isQueryBoundP_map_iff]
      exact frontend_effect .coin none _ _ 0 (rejected_frontend_coins owner _) before
  | ok outcome => cases outcome with
    | Err error => cases error with
      | Rejected _ =>
          simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
            StateT.run_map, isQueryBoundP_map_iff]
          exact frontend_effect .coin none _ _ 0 (restored_frontend_coins index owner _) before
      | Aborted _ =>
          simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
            StateT.run_map, isQueryBoundP_map_iff]
          exact frontend_effect .coin none _ _ 0 (rejected_frontend_coins owner _) before
    | Ok authenticated => exact isQueryBoundP_pure _ _ _

/-- The actual active Finish preparation and every rejected-response abort make zero operational coin requests. -/
theorem active_tail_coins {P : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
      (n := n) (P := P) setup index owner oneTime pending aborted packet).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
  simp only [StateT.run_bind]
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · exact frontend_effect .coin none _ _ 0 (prepare_frontend_coins setup index pending aborted packet) before
  · intro result _
    exact choice_tail_coins index owner oneTime result.1 result.2

/-- Complete actual stored-owner Finish preparation has zero operational coin cost on every missing owner, wrong phase, moved-state failure and response outcome. -/
theorem prepare_tail_coins {P : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
      (n := n) (mlSource := source) (P := P) setup index packet).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 := by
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
          | ok aborted => exact active_tail_coins setup index owner oneTime pending aborted packet before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_frontend_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_frontend_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.active_tail_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.active_tail_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_tail_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_tail_coins

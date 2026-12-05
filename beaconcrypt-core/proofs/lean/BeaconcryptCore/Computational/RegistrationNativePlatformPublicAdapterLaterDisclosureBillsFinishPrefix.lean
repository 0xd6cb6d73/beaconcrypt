-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsResponse
/-! Actual moved-phase and mandatory-response Finish prefix hash bounds, including every missing owner, phase refusal and rejected response. -/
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
/-- Moving the owner phase to Aborted is local; the mandatory source prefix retains exactly the response frontend's two-hash allowance. -/
theorem prepare_frontend_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
      (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
      setup index pending aborted packet).run owners).run environment).IsQueryBoundP
        (TrustedHash (KemSK := KemSK)) 2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
    RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify, pure_bind]
  exact response_frontend_hash setup pending _ _ environment

private theorem rejected_frontend_hash {X : Type} (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : X) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) owner reply).run owners).run environment).IsQueryBoundP
        (TrustedHash (KemSK := KemSK)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected,
    RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect,
    StateT.run_lift, StateT.run_pure, bind_pure_comp, TrustedHash, Hash]

/-- A pre-verification rejection (c5ed42a8) only writes back the stored phase, so it makes no World request. -/
private theorem restored_frontend_hash {X : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : X) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) index owner reply).run owners).run environment).IsQueryBoundP
        (TrustedHash (KemSK := KemSK)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored, RegistrationNativeBeaconFrontend.updatePhase,
    seqRight_eq_bind]

private theorem choice_tail_hash {P : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail
      (n := n) (KemSK := KemSK) (P := P) index owner oneTime reply) 0 := by
  cases reply with
  | fail error | div =>
      intro before
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
        StateT.run_map, isQueryBoundP_map_iff]
      exact frontend_hash none _ _ 0 (rejected_frontend_hash owner _) before
  | ok outcome => cases outcome with
    | Err error => cases error with
      | Rejected _ =>
          intro before
          simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
            StateT.run_map, isQueryBoundP_map_iff]
          exact frontend_hash none _ _ 0 (restored_frontend_hash index owner _) before
      | Aborted _ =>
          intro before
          simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail,
            StateT.run_map, isQueryBoundP_map_iff]
          exact frontend_hash none _ _ 0 (rejected_frontend_hash owner _) before
    | Ok authenticated => intro before; exact isQueryBoundP_pure _ _ _

/-- The actual external active Finish prefix has two shared hashes; every rejected response executes its original hash-free abort. -/
theorem active_tail_hash {P : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
      (n := n) (P := P) setup index owner oneTime pending aborted packet) 2 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
  simp only [StateT.run_bind]
  apply isQueryBoundP_bind (n := 2) (m := 0)
  · exact frontend_hash none _ _ 2 (prepare_frontend_hash setup index pending aborted packet) before
  · intro result _
    exact choice_tail_hash index owner oneTime result.1 result.2

/-- The complete actual stored-owner Finish preparation has the two-hash source response allowance on all owner and phase paths. -/
theorem prepare_tail_hash {P : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
      (n := n) (mlSource := source) (P := P) setup index packet) 2 := by
  intro before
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
          | ok aborted => exact active_tail_hash setup index owner oneTime pending aborted packet before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_frontend_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_frontend_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.active_tail_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.active_tail_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_tail_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_tail_hash

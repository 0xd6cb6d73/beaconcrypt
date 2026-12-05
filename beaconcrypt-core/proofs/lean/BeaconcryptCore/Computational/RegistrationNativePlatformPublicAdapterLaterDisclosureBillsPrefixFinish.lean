-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixAgreement
/-! Complete actual native Word Finish pays128 for mandatory response authentication and64 for the optional original record continuation. Actual owner selection, malformed packets, logged agreement, all failure/abort/install branches and final native state commit remain in the source AST. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (qSign : Nat) (caps : Caps) (qEncap : Nat)
local notation "C" => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps qEncap
private theorem rejected_fee (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted C (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply)).run owners).run environment) 0 := by
  apply prefix_world_fee qSign caps qEncap _ _ 0 owners environment
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected, seqRight_eq_bind,
    StateT.run_bind, StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map,
    Weighted, isQueryBound_map_iff] using
    (prefix_abort_source_fee (n := n) (KemSK := KemSK) owner owners environment)
/-- The literal actual moved-owner response prefix pays its two shared hash positions and no other native uniform work. -/
theorem prefix_prepare_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted C (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)).run owners).run environment) 128 := by
  apply prefix_world_fee qSign caps qEncap _ _ 128 owners environment
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
    StateT.run_bind, RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, pure_bind]
  exact prefix_response_source_fee setup pending _ _ environment
private theorem after_authentication_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted C (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication
      setup wire index owner oneTime authenticated).run owners).run environment) 64 := by
  change Weighted C (do
    let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2) 64
  exact PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 0 64
    (prefix_agreement_program_fee qSign caps qEncap setup owner oneTime authenticated environment)
    (fun agreed => prefix_continuation_fee qSign caps qEncap setup wire index owner agreed.1 owners agreed.2)
/-- The pre-verification rejection write-back (c5ed42a8) has no native fee. -/
private theorem restored_fee (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted C (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner reply)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner reply)).run owners).run environment) 0 := by
  apply prefix_world_fee qSign caps qEncap _ _ 0 owners environment
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored, RegistrationNativeBeaconFrontend.updatePhase,
    seqRight_eq_bind, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, Weighted]
  trivial

private theorem choice_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted C (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice setup wire index owner oneTime reply).run owners).run environment) 64 := by
  cases reply with
  | fail error | div =>
    exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ 0 64 (rejected_fee qSign caps qEncap owner _ owners environment) (by omega)
  | ok result =>
    cases result with
    | Err previous =>
      cases previous with
      | Rejected _ =>
        exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ 0 64 (restored_fee qSign caps qEncap index owner _ owners environment) (by omega)
      | Aborted _ =>
        exact PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ 0 64 (rejected_fee qSign caps qEncap owner _ owners environment) (by omega)
    | Ok authenticated => exact after_authentication_fee qSign caps qEncap setup wire index owner oneTime authenticated owners environment
private theorem active_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted C (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active setup wire index owner oneTime pending aborted packet).run owners).run environment) 192 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active, StateT.run_bind]
  exact PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 128 64
    (prefix_prepare_fee qSign caps qEncap setup index pending aborted packet owners environment)
    (fun checked => choice_fee qSign caps qEncap setup wire index owner oneTime checked.1.1 checked.1.2 checked.2)
private theorem finish_body_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted C (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run owners).run environment) 192 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish, StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => trivial
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins scalar | established completed | aborted control =>
      simp only [phase, StateT.run_pure]
      trivial
    | initSent pending oneTime =>
      simp only [phase]
      cases abortedEq : pending.aborted_state with
      | fail error | div => trivial
      | ok control => exact active_fee qSign caps qEncap setup wire index owner oneTime pending control packet owners environment
private theorem commit_fee (body : (Value × RegistrationNativeBeaconFrontend.State source) ×
    RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    Weighted C (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
    Weighted, isQueryBound_query_bind_iff]
/-- The complete actual native Word Finish callback derives its192-byte source fee internally, including its original native get/body/get/put wrapper. -/
theorem prefix_finish_fee (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    Weighted C (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup wire index packet) 192 := by
  change Weighted C (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)) 192
  apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 0 192
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
      Weighted, isQueryBound_query_iff]
  · intro opened
    rw [← Nat.add_zero 192]
    exact PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 192 0
      (finish_body_fee qSign caps qEncap setup wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world))
      (commit_fee qSign caps qEncap)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_prepare_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_prepare_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_finish_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_finish_fee

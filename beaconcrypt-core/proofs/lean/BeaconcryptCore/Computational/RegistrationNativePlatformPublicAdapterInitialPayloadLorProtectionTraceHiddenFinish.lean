-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves
/-! The original corrected Finish moves its owner terminal before authentication and retains every abort, hidden material reply and assigned-ID continuation under the actual hidden backend. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation (nativeImpl wordImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves (effects_source abort_source complete_source)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (localScalar : Option PqxdhJointGapDh.ScalarBytes)
local notation "nativeLocal" => nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar
local notation "wordLocal" => wordImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar
attribute [local irreducible] RegistrationBeaconReferenceCompiler.agreement
  RegistrationNativeSecretWordBeaconCompiler.agreement RegistrationNativePlatformBeaconMaterialFrontend.complete
  RegistrationNativePlatformSecretWordFinish.complete
/-- The actual agreement and material continuation preserve the same captured owner, full environment and optional hidden source outcomes. -/
theorem phase_source (owner current : SelectedOwner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (env : EnvState RegistrationServerRoleBackend.State) :
    simulateQ nativeLocal
      (((RegistrationNativePlatformBeaconPhase.phase setup wire owner oneTime authenticated).run current).run env) =
    simulateQ wordLocal
      (((RegistrationNativePlatformSecretWordFinish.phase setup wire owner oneTime authenticated).run current).run env) := by
  simp only [RegistrationNativePlatformBeaconPhase.phase, RegistrationNativePlatformSecretWordFinish.phase,
    StateT.run_bind, StateT.run_lift, bind_pure_comp, simulateQ_bind, bind_map_left]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement.agreement
    setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner oneTime authenticated env, bind_map_left]
  refine bind_congr (fun reached => ?_)
  simp only [Prod.map, id_eq]
  cases accepted : reached.1 with
  | fail error | div =>
    simp only [RegistrationNativeSecretWordBeaconRoot.restore, RegistrationNativePlatformBeaconContinuation.afterPrepared,
      RegistrationNativePlatformSecretWordFinish.afterPrepared, seqRight_eq_bind, StateT.run_bind,
      StateT.run_pure, simulateQ_bind, simulateQ_pure]
    rw [abort_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner current reached.2]
  | ok selectedReady =>
    cases selectedReady with
    | none =>
      simp only [RegistrationNativeSecretWordBeaconRoot.restore, Option.map_none,
        RegistrationNativePlatformBeaconContinuation.afterPrepared, RegistrationNativePlatformSecretWordFinish.afterPrepared,
        seqRight_eq_bind, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
      rw [abort_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner current reached.2]
    | some ready =>
      simp only [RegistrationNativeSecretWordBeaconRoot.restore, Option.map_some,
        RegistrationNativePlatformBeaconContinuation.afterPrepared, RegistrationNativePlatformSecretWordFinish.afterPrepared]
      exact complete_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar
        setup.source wire.frameWrite owner current ready reached.2
attribute [local irreducible] RegistrationNativePlatformBeaconPhase.phase RegistrationNativePlatformSecretWordFinish.phase
  RegistrationAuthenticationCompiler.callbacks RegistrationResponseExecutor.begin
/-- The full corrected Finish retains terminal movement before authentication and every optional failure-prefix poststate under the actual hidden backend. -/
theorem finish_source (mldsa : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner mldsa) (env : EnvState RegistrationServerRoleBackend.State) :
    simulateQ nativeLocal
      (((RegistrationNativePlatformBeaconReferenceFinish.finish setup wire mldsa packet).run owner).run env) =
    simulateQ wordLocal
      (((RegistrationNativePlatformSecretWordFinish.finish setup wire mldsa packet).run owner).run env) := by
  simp only [RegistrationNativePlatformBeaconReferenceFinish.finish, RegistrationNativePlatformSecretWordFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases phaseShape : owner.phase with
  | fresh | freshWithCoins oneTime | established completed | aborted control => rfl
  | initSent pending oneTime =>
    cases moved : pending.aborted_state with
    | fail error | div => simp only [moved, StateT.run_pure, simulateQ_pure]
    | ok aborted =>
      simp only [moved, StateT.run_modify, pure_bind, StateT.run_bind, StateT.run_lift,
        bind_pure_comp, simulateQ_bind, bind_map_left]
      rw [effects_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar]
      refine bind_congr (fun authenticated => ?_)
      cases authenticated with
      | fail error | div =>
        simp only [seqRight_eq_bind, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
        rw [abort_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner _ env]
      | ok acceptedResponse =>
        cases acceptedResponse with
        | Err previous => cases previous with
          | Rejected _ =>
            simp only [seqRight_eq_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
          | Aborted _ =>
            simp only [seqRight_eq_bind, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
            rw [abort_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner _ env]
        | Ok accepted =>
          exact phase_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner _ oneTime accepted env
#guard_full_output_values phase_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement.agreement, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.complete_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.abort_source]
#guard_full_output_values finish_source includes [phase_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.effects_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.abort_source]
#guard_full_output_values finish_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish.phase_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish.phase_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish.finish_source

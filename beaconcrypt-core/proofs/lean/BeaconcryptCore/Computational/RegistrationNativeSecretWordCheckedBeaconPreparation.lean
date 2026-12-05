-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedBeaconAgreement
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedMaterial

/-! The actual Beacon consumes InitSent before optional packet admission, runs the real response authentication and only then prepares its checked private root reference. This source equation includes malformed optional packets, native errors and every reached owner/environment field. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedBeaconPreparation
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeSecretWordMessage (input)
open RegistrationNativeSecretWordChecked (native implementation)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open PqxdhJointIdentity (IdentitySeed)
open PqxdhJointGapDh (ScalarBytes)
variable {n : Nat} {ι KemSK Auxiliary : Type} {base : OracleSpec ι}

attribute [local irreducible] RegistrationBeaconReferenceCompiler.agreement
  RegistrationNativeSecretWordBeaconCompiler.agreement native implementation
  RegistrationResponseExecutor.begin RegistrationAuthenticationCompiler.callbacks

private theorem mapResult_ofResult (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (result : RustM (Option RegistrationNativeSecretWordMessage.BeaconReady)) :
    RegistrationBeaconReferenceCompiler.Preparation.mapResult (RegistrationNativeSecretWordMessage.BeaconReady.eval candidate)
      (RegistrationBeaconReferenceCompiler.Preparation.ofResult result) =
      RegistrationBeaconReferenceCompiler.Preparation.ofResult (RegistrationNativeSecretWordBeaconRoot.restore candidate result) := by
  cases result <;> rfl

/-- Restated for c5ed42a8: complete actual response preparation retains terminal-before-parse behavior, the pre-verification rejection and the entire reached source state; the ready word is relabelled by its candidate evaluation. -/
theorem preparation (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool) (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (seed : IdentitySeed) (scalar : ScalarBytes) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    simulateQ (native (n := n) setup.source inside candidate (input setup.joint setup.dh seed scalar))
      (((RegistrationBeaconReferenceCompiler.finishPreparation setup source packet).run owner).run env) =
      (fun result => ((RegistrationBeaconReferenceCompiler.Preparation.mapResult
          (RegistrationNativeSecretWordMessage.BeaconReady.eval candidate) result.1.1, result.1.2), result.2)) <$>
        simulateQ (implementation setup.source inside candidate (input setup.joint setup.dh seed scalar))
          (((RegistrationNativeSecretWordBeaconCompiler.finishPreparation setup source packet).run owner).run env) := by
  simp only [RegistrationBeaconReferenceCompiler.finishPreparation,
    RegistrationNativeSecretWordBeaconCompiler.finishPreparation, StateT.run_bind, StateT.run_get, pure_bind]
  cases phase : owner.phase with
  | fresh | freshWithCoins oneTime | established completed | aborted control => rfl
  | initSent pending oneTime =>
    cases moved : pending.aborted_state with
    | fail error | div =>
        simp only [moved, StateT.run_pure, simulateQ_pure, map_pure]
        rfl
    | ok aborted =>
      simp only [moved, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_lift, bind_pure_comp,
        simulateQ_bind, bind_map_left, map_bind]
      rw [RegistrationNativeSecretWordCheckedMaterial.effects setup.source inside candidate
        (input setup.joint setup.dh seed scalar)]
      apply bind_congr
      intro checked
      cases checked with
      | fail error | div => simp only [StateT.run_pure, simulateQ_pure, map_pure, RegistrationBeaconReferenceCompiler.Preparation.mapResult]
      | ok checked =>
          cases checked with
          | Err error => cases error with
            | Rejected _ =>
                simp only [seqRight_eq_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
                  map_pure, RegistrationBeaconReferenceCompiler.Preparation.mapResult]
            | Aborted _ =>
                simp only [StateT.run_pure, simulateQ_pure, map_pure, RegistrationBeaconReferenceCompiler.Preparation.mapResult,
                  Option.map_none]
          | Ok authenticated =>
              simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
              rw [RegistrationNativeSecretWordCheckedBeaconAgreement.agreement setup inside candidate seed scalar owner oneTime authenticated env]
              simp only [Functor.map_map, Prod.map, id_eq, mapResult_ofResult]
end BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedBeaconPreparation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedBeaconPreparation.preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedBeaconPreparation.preparation

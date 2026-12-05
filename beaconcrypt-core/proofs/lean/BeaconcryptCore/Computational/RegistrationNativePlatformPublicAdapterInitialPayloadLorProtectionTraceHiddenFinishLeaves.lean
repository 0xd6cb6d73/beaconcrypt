-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordFinish
/-! The actual hidden Finish leaves retain aborts, optional material replies and the same assigned-ID first-record continuation for either selected or ordinary local owners. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation (nativeImpl wordImpl)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeSecretWordMessage (BeaconReady zero)
open RegistrationNativeSecretWordInterface (effect)
variable {n : Nat} {I KemSK Auxiliary A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (localScalar : Option PqxdhJointGapDh.ScalarBytes)
local notation "nativeLocal" => nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar
local notation "wordLocal" => wordImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar
private theorem effects_dictionary : nativeLocal ∘ₛ RegistrationBeaconReferenceCompiler.effect = wordLocal ∘ₛ effect := by
  cases localScalar <;> funext query
  all_goals simp only [nativeImpl, wordImpl, QueryImpl.apply_compose,
    RegistrationNativePublicOwners.ordinary, RegistrationNativeSecretWordOwners.ordinary,
    RegistrationBeaconReferenceCompiler.effect, RegistrationNativeSecretWordInterface.effect,
    RegistrationNativeSecretWordCheckedFrontend.realization, RegistrationNativePublicFrontend.liftLocal,
    RegistrationNativeSecretWordInterface.liftLocal, simulateQ_spec_query]
/-- Actual local environment programs keep every World effect, reply and reached hidden backend under symbolic realization. -/
theorem effects_source (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) A) :
    simulateQ nativeLocal (simulateQ RegistrationBeaconReferenceCompiler.effect work) =
      simulateQ wordLocal (simulateQ effect work) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, effects_dictionary]
/-- The actual material query preserves every hidden or absent reply and full source state for either local-owner route. -/
theorem demand_source (reference : RegistrationNativeSecretWordMessage.Message) :
    simulateQ nativeLocal
      (RegistrationNativePlatformBeaconMaterialInterpreter.demand (RegistrationNativeSecretWordMessage.eval candidate reference)) =
    simulateQ wordLocal (RegistrationNativeSecretWordInterface.demand reference) := by
  cases localScalar <;> funext before
  all_goals simp only [nativeImpl, wordImpl, QueryImpl.apply_compose,
    RegistrationNativePublicOwners.ordinary, RegistrationNativeSecretWordOwners.ordinary,
    RegistrationNativePlatformBeaconMaterialInterpreter.demand, RegistrationNativeSecretWordInterface.demand,
    RegistrationNativeSecretWordCheckedFrontend.realization, RegistrationNativePublicFrontend.liftLocal,
    RegistrationNativeSecretWordInterface.liftLocal, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler]
  all_goals rfl
/-- The actual chosen first-record continuation uses the same public descriptor, material choice, assigned identifier and installation effects. -/
theorem chosen_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : BeaconReady) (choice : RegistrationNativePairedChoice.Choice n)
    (env : EnvState Auxiliary) :
    simulateQ nativeLocal
      (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer RegistrationBeaconReferenceCompiler.effect owner (ready.eval candidate) choice).run current).run env) =
    simulateQ wordLocal
      (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer effect owner (ready.eval zero) choice).run current).run env) := by
  change simulateQ nativeLocal (simulateQ RegistrationBeaconReferenceCompiler.effect
    (((RegistrationNativePlatformBeaconMaterialFrontend.program crypto writer owner (ready.eval candidate) choice).run current).run env)) = _
  rw [effects_source]
  rfl
private theorem effect_query_source (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    simulateQ nativeLocal (RegistrationBeaconReferenceCompiler.effect query) = simulateQ wordLocal (effect query) := by
  simpa only [simulateQ_spec_query] using effects_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar
    ((PqxdhRecordLiftInterface.EnvEffects n).query query : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) _)
/-- The source abort retains the same reached owner/environment and exact World update. -/
theorem abort_source (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    simulateQ nativeLocal
      (((RegistrationNativePlatformBeaconMaterialFrontend.abort RegistrationBeaconReferenceCompiler.effect owner).run current).run env) =
    simulateQ wordLocal
      (((RegistrationNativePlatformBeaconMaterialFrontend.abort effect owner).run current).run env) := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run_lift, bind_pure_comp,
    StateT.run_map, simulateQ_map]
  rw [effect_query_source]
/-- The corrected material continuation retains every absent or hidden reply, abort and assigned-ID completion effect after symbolic reference evaluation. -/
theorem complete_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : BeaconReady) (env : EnvState Auxiliary) :
    simulateQ nativeLocal
      (((RegistrationNativePlatformBeaconMaterialFrontend.complete crypto writer RegistrationBeaconReferenceCompiler.effect
        RegistrationNativePlatformBeaconMaterialInterpreter.demand owner (ready.eval candidate)).run current).run env) =
    simulateQ wordLocal
      (((RegistrationNativePlatformSecretWordFinish.complete crypto writer owner ready).run current).run env) := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.complete, RegistrationNativePlatformSecretWordFinish.complete,
    StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, simulateQ_bind, BeaconReady.eval]
  rw [demand_source]
  refine bind_congr (fun choice => ?_)
  cases choice with
  | none =>
    simp only [seqRight_eq_bind, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
    rw [abort_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner current env]
  | some choice =>
    exact chosen_source setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar
      crypto writer owner current ready choice env
#guard_full_output_values effects_source includes [effects_dictionary]
#guard_full_output_values chosen_source includes [effects_source]
#guard_full_output_values abort_source includes [effect_query_source]
#guard_full_output_values complete_source includes [demand_source, abort_source, chosen_source]
#guard_full_output_values complete_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.effects_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.demand_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.demand_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.chosen_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.chosen_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.abort_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.abort_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.complete_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishLeaves.complete_source

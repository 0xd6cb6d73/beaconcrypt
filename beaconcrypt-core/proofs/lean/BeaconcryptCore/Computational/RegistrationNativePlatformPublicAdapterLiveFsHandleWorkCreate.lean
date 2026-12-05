-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkRecordWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBeaconRun

/-! Actual constructor work retains both detached local states, the complete changing Word and the original fresh-state Beacon commit. Its two fixed-size samplers and source callback syntax are counted internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Auxiliary Value : Type}
variable {base : OracleSpec I}

/-- A local body's bound retains both actual returned local states and the complete reached Word through fresh commit. -/
theorem beacon_work_cost
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT EnvH (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) Value)
    (cap : Nat) (bounded : ∀ owners env before, (((work.run owners).run env).run before).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) : ((beaconWorkH work).run before).IsTotalQueryBound cap := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using bounded
    (maskNativeH before.1.1).beacons (envPartH (maskNativeH before.1.1).server.world)
    ((maskNativeH before.1.1, before.1.2), before.2)

private theorem source_effect_queries (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.effect (KemSK := KemSK) query).run owners).run env).IsTotalQueryBound 1 := by
  simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp,
    IsTotalQueryBound, isQueryBound_map_iff, isQueryBound_query_iff]

private theorem source_kem_queries
    (query : (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.kem (n := n) query).run owners).run env).IsTotalQueryBound 1 := by
  simp [RegistrationNativeBeaconFrontend.kem, StateT.run_lift, bind_pure_comp,
    IsTotalQueryBound, isQueryBound_map_iff, isQueryBound_query_iff]

private theorem source_sample_queries (work : ProbComp Value) (count : Nat)
    (bounded : work.IsTotalQueryBound count) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) work).run owners).run env).IsTotalQueryBound count := by
  simpa only [RegistrationNativeBeaconFrontend.sample, Nat.mul_one] using
    nested_program_cost (fun query => RegistrationNativeBeaconFrontend.effect (.inl query)) work count 1 bounded
      (fun query current environment => source_effect_queries (.inl query) current environment) owners env

private theorem source_prepare_queries (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : Std.U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.prepare (n := n) (KemSK := KemSK) source edPin mlPin keyId).run owners).run env).IsTotalQueryBound 64 := by
  simp only [RegistrationNativeBeaconFrontend.prepare]
  cases started : registration.begin_server_pin ⟨edPin, keyId⟩ mlPin with
  | fail error => simp only [StateT.run_pure]; trivial
  | div => simp only [StateT.run_pure]; trivial
  | ok pin =>
    simp only [StateT.run_bind]
    apply isTotalQueryBound_bind (n₁ := 32) (n₂ := 32)
      (source_sample_queries PqxdhJointIdentity.sampleSeed 32 PqxdhJointIdentity.sampleSeed_uniform_bound owners env)
    intro identity
    rcases identity with ⟨⟨identity, afterIdentity⟩, afterEnv⟩
    simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
      source_sample_queries (n := n) (KemSK := KemSK) PqxdhJointGapDh.sampleScalar 32
        PqxdhJointGapDh.sampleScalar_uniform afterIdentity afterEnv

private theorem source_append_queries (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Array U8 32#usize) (keyId : Std.U64) (pin : session.ServerAuthenticationPin)
    (identity : PqxdhJointIdentity.IdentitySeed) (prekey : PqxdhJointGapDh.ScalarBytes)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.appendBorn (n := n) setup source edPin keyId pin identity prekey).run owners).run env).IsTotalQueryBound 2 := by
  simp only [RegistrationNativeBeaconFrontend.appendBorn, StateT.run_bind]
  apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 1) (source_kem_queries (.inr (.inl .create)) owners env)
  intro born
  rcases born with ⟨⟨born, current⟩, environment⟩
  apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
    (source_effect_queries (.inr (.appendOwner keyId edPin .fresh)) current environment)
  intro appended
  simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
  trivial

private theorem source_create_queries (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : Std.U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId).run owners).run env).IsTotalQueryBound 66 := by
  simp only [RegistrationNativeBeaconFrontend.create, StateT.run_bind]
  apply isTotalQueryBound_bind (n₁ := 64) (n₂ := 2) (source_prepare_queries edPin mlPin keyId owners env)
  intro prepared
  rcases prepared with ⟨⟨prepared, current⟩, environment⟩
  cases prepared with
  | fail error => trivial
  | div => trivial
  | ok prepared =>
    cases prepared with
    | none => trivial
    | some ready => exact source_append_queries setup edPin keyId ready.pin ready.identity ready.prekey current environment

/-- A uniform allowance includes real effects, classical scalar generation and the original private provider. -/
def trustedCost (qKeygen qEncap : Nat) : Nat := 64 + 32 + providerCost qKeygen qEncap

/-- Every original constructor source query is charged at the actual trusted callback. -/
def createCost (qKeygen qEncap : Nat) : Nat := 66 * trustedCost qKeygen qEncap

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget}

/-- The SAME Ready/Prepared source-runtime trusted leaf is bounded at EVERY complete Word state. -/
theorem trusted_create_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : StateH n source P KemSK) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    let cfg := cfgAt configuration target ready prepared
    ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge query).run
      before).IsTotalQueryBound (trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  rcases query with effect | (other | (pool | key))
  · exact (finish_native_cost (worldWorkH (effectsH effect)) 64
      (fun state => world_work_cost (effectsH effect) 64 (fun world => effects_cost effect world) state) before).mono
      (show 64 ≤ trustedCost qKeygen qEncap by unfold trustedCost; omega)
  · exact (primitive_other_cost cfg.setup cfg.checks cfg.representation cfg.created.seed other before).mono
      (show 32 ≤ trustedCost qKeygen qEncap by unfold trustedCost; omega)
  · cases pool with
    | create =>
      exact (provider_query_cost configuration target ready prepared false (.inr (.inl .create)) before
        qKeygen qEncap keygenBound encapBound functional).mono
        (show providerCost qKeygen qEncap ≤ trustedCost qKeygen qEncap by unfold trustedCost; omega)
    | reveal handle => trivial
    | decapsulate handle ciphertext => trivial
  · trivial

/-- The complete actual constructor and fresh-state Beacon merge use only original primitive resource forms. -/
theorem create_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : Std.U64)
    (before : StateH n source P KemSK) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    let cfg := cfgAt configuration target ready prepared
    ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
      edPin mlPin keyId).run before).IsTotalQueryBound (createCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  apply beacon_work_cost _ (createCost qKeygen qEncap) _ before
  intro owners env current
  change ((simulateQ (trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge)
    (((RegistrationNativeBeaconFrontend.create (n := n) cfg.setup source edPin mlPin keyId).run owners).run env)).run
      current).IsTotalQueryBound (66 * trustedCost qKeygen qEncap)
  exact state_program_cost _ _ 66 (trustedCost qKeygen qEncap)
    (source_create_queries cfg.setup edPin mlPin keyId owners env)
    (fun query state => trusted_create_cost configuration target ready prepared query state qKeygen qEncap
      keygenBound encapBound functional) current

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_work_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_work_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.trustedCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.trustedCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.createCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.createCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.trusted_create_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.trusted_create_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.create_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.create_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_work_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.trusted_create_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.provider_query_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_other_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.create_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_work_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.trusted_create_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.create_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

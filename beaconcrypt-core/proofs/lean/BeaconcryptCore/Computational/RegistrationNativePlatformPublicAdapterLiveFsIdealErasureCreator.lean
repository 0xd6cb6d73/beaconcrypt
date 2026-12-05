-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureAction
/-! Rejoin the original Create generation with its actual frontend and environment. Concrete query effects supply all field preservation internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native State Env envPart withEnv)

/-- Restoring exactly the supplied environment projection retains the entire original environment. -/
theorem with_env_part {n : Nat} (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Environment n) :
    withEnv before (envPart before) = before := rfl

/-- The concrete world lens preserves all four extra environment coordinates on the same supported result. -/
theorem world_work_environment {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordState n)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork work).run before)) :
    envPart result.2.1.1.server.world = envPart before.1.1.server.world := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork, StateT.run, Functor.map_map] at supported
  obtain ⟨raw, _, same⟩ := mem_support_map_peel _ _ supported
  cases same
  rfl

/-- The actual current mask leaves the extra environment coordinates intact. -/
theorem world_masked_environment {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n) query × State n source P KemSK)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries query).run before)) :
    envPart result.2.1.1.server.world = envPart before.1.1.server.world := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
    finish_native_run] at supported
  obtain ⟨raw, raw_supported, same⟩ := mem_support_map_peel _ _ supported
  cases same
  change envPart raw.2.1.1.server.world = envPart before.1.1.server.world
  exact world_work_environment (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects query) before raw raw_supported

/-- The actual provider lens retains the extra environment on the same full supported result. -/
theorem provider_work_environment {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork work)).run before)) :
    envPart result.2.1.1.server.world = envPart before.1.1.server.world := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork, StateT.run, simulateQ_map] at supported
  obtain ⟨raw, _, same⟩ := mem_support_map_peel _ _ supported
  cases same
  rfl

section Creator
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- Every actual allowed Create leaf retains the complete extra environment. -/
theorem trusted_create_environment (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed edPin keyId query)
    (before : State n source P KemSK)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK) query × State n source P KemSK)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
        setup checks representation created selected pairs publicKey challenge query).run before)) :
    envPart result.2.1.1.server.world = envPart before.1.1.server.world := by
  rcases allowed with ⟨coin, rfl⟩ | rfl | rfl
  · exact world_masked_environment (.inl coin) before result supported
  · exact provider_work_environment
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl .create))) before result supported
  · exact world_masked_environment (.inr (.appendOwner keyId edPin .fresh)) before result supported

/-- The original premise-free query restriction supplies the entire Create generation environment frame internally. -/
theorem create_generation_environment (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
        (n := n) (source := source) setup edPin mlPin keyId [])).run before)) :
    envPart result.2.1.1.server.world = envPart before.1.1.server.world :=
  allowed_run_preserves_field _
    (fun current : State n source P KemSK => envPart current.1.1.server.world) _
    (fun query proof current actual support_actual => trusted_create_environment setup checks representation created
      selected pairs publicKey challenge edPin keyId query proof current actual support_actual)
    _ (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries
      setup edPin mlPin keyId []) before result supported

/-- The extra-environment rejoin cancels on the same actual supported Create generation, with the frame proved internally. -/
theorem create_generation_env_rejoin (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) :
    (fun result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK =>
      (result.1,
        (({ result.2.1.1 with server := { result.2.1.1.server with
            world := withEnv result.2.1.1.server.world (envPart before.1.1.server.world) } }, result.2.1.2),
          result.2.2))) <$>
        (simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
            setup checks representation created selected pairs publicKey challenge)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
            (n := n) (source := source) setup edPin mlPin keyId [])).run before =
      (simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
          setup checks representation created selected pairs publicKey challenge)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
          (n := n) (source := source) setup edPin mlPin keyId [])).run before := by
  rw [← bind_pure_comp]
  calc
    _ = _ >>= pure := bind_congr_of_forall_mem_support _ (fun result supported => by
      have retained := create_generation_environment setup checks representation created
        selected pairs publicKey challenge edPin mlPin keyId before result supported
      rw [← retained, with_env_part])
    _ = _ := bind_pure _

/-- The public original-program equation specializes to the exact uninstrumented frontend action and unchanged extra environment. -/
theorem frontend_create_program {Auxiliary : Type} (edPin : Array U8 32#usize)
    (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId :
      RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary _).run owners).run environment =
      (fun result => (result, environment)) <$>
        RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
          (n := n) (source := source) setup edPin mlPin keyId owners := by
  have actual := RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_run
    (QueryImpl.ofLift (RegistrationNativeBeaconFrontend.Trusted n KemSK)
      (OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)))
    setup edPin mlPin keyId owners environment
  simpa only [RegistrationNativePlatformGenericBundle.liftLegacy, StateT.run,
    simulateQ_ofLift_eq_self] using actual

end Creator
#guard_full_output_values create_generation_environment includes [allowed_run_preserves_field, trusted_create_environment]
#guard_full_output_values frontend_create_program includes [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_run, simulateQ_ofLift_eq_self]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.with_env_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.with_env_part

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_work_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_work_environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_masked_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_masked_environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.provider_work_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.provider_work_environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.trusted_create_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.trusted_create_environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_env_rejoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_env_rejoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.frontend_create_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.frontend_create_program

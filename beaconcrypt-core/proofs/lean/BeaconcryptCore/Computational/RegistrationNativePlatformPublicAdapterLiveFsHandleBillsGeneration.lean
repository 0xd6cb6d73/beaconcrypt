-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBillsClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource

/-! The actual unseeded Server constructor bills its original Ed generation and ML-DSA credential generation before Ready. The configured Ed sampler already returns the original nonoptional seed, so its cost is obtained directly from its joint marginal without assuming an inhabitant of an unrelated optional-failure type. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type} {base : OracleSpec I}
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

private theorem ed_query_budget (rng : R) :
    (originalGenerators.edGenerate configuration.generator rng).run.IsTotalQueryBound 32 := by
  have mapped : (Prod.fst <$> configuration.edGeneration.joint rng).IsTotalQueryBound 32 := by
    rw [configuration.edGeneration.nativeMarginal]
    exact PqxdhJointIdentity.sampleSeed_uniform_bound
  have raw : (configuration.edGeneration.joint rng).IsTotalQueryBound 32 :=
    (isQueryBound_map_iff _ _ _ _ _).mp mapped
  rw [configuration.edGeneration.operation, RustT.run_lift, Functor.map_map]
  exact (isQueryBound_map_iff _ _ _ _ _).mpr raw

variable [AdapterServerConstructorPrimitive.Standard]

/-- Actual startup credential generation, before Ready, is billed under the original generation premise. -/
theorem constructor_queries (qGenerate : Nat) (generation : source.generate.IsTotalQueryBound qGenerate)
    (identifier : U64) (rng : R) :
    (beaconcrypt_server_constructor_request.server.Server.try_new_with_rng (m := RustT ProbComp)
      configuration.generator identifier .None .None rng).run.IsTotalQueryBound (32 + qGenerate) := by
  rw [AdapterServerConstructorBody.honest]
  unfold AdapterServerConstructorBody.source
  apply RegistrationNativePlatformPublicAdapterStartupResource.rust_bind _ _ 32 qGenerate
  · exact ed_query_budget configuration rng
  · rintro ⟨signing, nextRng⟩
    cases signing with
    | Err error => simp only [RustT.run_pure]; trivial
    | Ok signing =>
      simpa only [Nat.add_zero] using
        (RegistrationNativePlatformPublicAdapterStartupResource.rust_bind
          (originalGenerators.mldsaGenerate configuration.generator nextRng) _ qGenerate 0
          (RegistrationNativePlatformPublicAdapterStartupResource.mldsa_operation configuration.generator configuration.view
            configuration.mlGeneration qGenerate generation nextRng)
          (by
            rintro ⟨identity, finalRng⟩
            cases identity with
            | Err error => simp only [RustT.run_pure]; trivial
            | Ok identity =>
              apply RegistrationNativePlatformPublicAdapterStartupResource.rust_bind _ _ 0 0
              · exact RegistrationNativePlatformPublicAdapterStartupResource.assemble identifier signing identity
              · intro server
                simp only [RustT.run_pure]
                trivial))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.constructor_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.constructor_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.constructor_queries includes [
  BeaconcryptCore.Computational.PqxdhJointIdentity.sampleSeed_uniform_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupResource.mldsa_operation,
  BeaconcryptCore.Refinement.AdapterServerConstructorBody.honest]

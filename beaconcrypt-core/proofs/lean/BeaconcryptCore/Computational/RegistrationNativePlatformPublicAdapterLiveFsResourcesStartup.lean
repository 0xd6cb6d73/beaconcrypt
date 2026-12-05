-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResourcesHandle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-! The separate startup-prefix resource clause required by coordinator decision 1375. Actual physical initialization, the original one-Prepared sampler, the literal outer context/start sampler and every original sampled world retain their accepted F32a bills. This conjunction is independent of root slots and supplied Ready/Prepared values, including when Accept+Finish is zero. It introduces no combined whole-run cap or caller execution certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session Direction LiveRespects depthBound)
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open PqxdhJointKdf
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context sampleContext sampleWorld)

variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (budget : PqxdhDeploymentInterface.Budget)

def StartupResources (qGenerate qKeygen qEncap : Nat) : Prop :=
  (∀ (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R),
    IsTotalQueryBound (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup
      configuration.generator configuration.view previous identityIndex identifier rng : ProbComp _)
      (32 + qGenerate)) ∧
  (∀ target : Session budget,
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2).IsTotalQueryBound
      (qKeygen + qKeygen * budget.create + qEncap)) ∧
  ((do
    let context ← sampleContext 1
    let start ← $ᵗ RootOutput
    pure (context, start)) : ProbComp (Context × RootOutput)).IsTotalQueryBound 172 ∧
  (∀ (direction : Direction) (selected other : Nat),
    (sampleWorld direction selected other).IsTotalQueryBound (96 + 76 * other + 76 * selected))

variable (qGenerate qKeygen qEncap : Nat)
variable (generation : source.generate.IsTotalQueryBound qGenerate)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
include generation keygenBound encapBound

theorem startup_resources :
    StartupResources (n := n) configuration budget qGenerate qKeygen qEncap := by
  constructor
  · intro previous identityIndex identifier rng
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.startup_queries (n := n)
      configuration qGenerate generation previous identityIndex identifier rng
  constructor
  · intro target
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.prepare_queries setup budget target
      qKeygen qEncap keygenBound encapBound
  constructor
  · exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.outer_context_start_queries
  intro direction selected other
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.sample_world_queries direction selected other

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.StartupResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.StartupResources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.StartupResources excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.startup_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.prepare_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.outer_context_start_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.sample_world_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.startup_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.startup_resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.startup_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.startup_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.prepare_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.outer_context_start_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.sample_world_queries]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceSourceRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider

/-! The source runtime fixes the actual configured KEM provider. Its complete handle-state calls retain the original key-generation and encapsulation coins and the literal32-byte first-getter draw. Functional decapsulation has no oracle call, for every private pool and phase. No whole-provider or method budget is supplied by the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhKemIndCca

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type}
variable {base : OracleSpec I}
/-- A public uniform allowance retains all three genuine KEM sampling cases. -/
def providerCost (qKeygen qEncap : Nat) : Nat := 32 + qKeygen + qEncap

private theorem coins_bound (work : ProbComp Value) (cap : Nat)
    (bounded : work.IsTotalQueryBound cap) :
    (simulateQ coins work).IsTotalQueryBound cap := by
  exact bounded.simulateQ_of_step (fun query => by
    simp [coins, IsTotalQueryBound, isQueryBound_query_iff])

private theorem provider_work_bound
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value)
    (cap : Nat) (bounded : ∀ state, (work.run state).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) :
    ((providerWorkH work).run before).IsTotalQueryBound cap := by
  simpa only [providerWorkH, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
    coins_bound (work.run before.1.2.1) cap (bounded _)

private theorem early_cost_le (qKeygen qEncap : Nat) (key : MlKem768PublicKey)
    (phase : RegistrationNativeSecretWordKemProvider.Phase)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) :
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost qKeygen qEncap key phase query ≤
      providerCost qKeygen qEncap := by
  rcases query with (other | publicKey) | (pool | publicKey)
  · simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinaryCost]
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinaryCost, providerCost]
    omega
  · cases pool <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinaryCost, providerCost] <;> omega
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost, providerCost]
    split_ifs <;> omega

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

/-- The SAME Ready identity/credential and Prepared provider data determine the source runtime. -/
noncomputable def cfgAt
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    Runtime n source P KemSK E base :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime configuration
    ready.initial.created ready.initial.credential target prepared

/-- Initializing this source runtime with the SAME Ready leaves every callback and Prepared field unchanged. -/
theorem cfgAt_initialized
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    initializedRuntime (cfgAt configuration target ready prepared) ready.initial =
      cfgAt configuration target ready prepared := rfl

/-- Every private provider call at the actual source runtime has its public allowance, at EVERY full handle state. -/
theorem provider_query_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    let cfg := cfgAt configuration target ready prepared
    ((kemProviderH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before).IsTotalQueryBound
      (providerCost qKeygen qEncap) := by
  change ((kemProviderH setup target.2.val prepared.pairs prepared.publicKey prepared.challenge exposed query).run before).IsTotalQueryBound
    (providerCost qKeygen qEncap)
  have earlyBound (request : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
      (state : RegistrationNativeSecretWordKemProvider.State KemSK) :
      ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem target.2.val
        prepared.pairs prepared.publicKey prepared.challenge request).run state).IsTotalQueryBound
        (providerCost qKeygen qEncap) :=
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.early_draws setup target.2.val
      prepared.pairs prepared.publicKey prepared.challenge request state qKeygen qEncap
      keygenBound encapBound functional).mono (early_cost_le qKeygen qEncap prepared.publicKey state.2 request)
  rcases query with (other | key) | (pool | key)
  · exact provider_work_bound _ _ (earlyBound _) before
  · exact provider_work_bound _ _ (earlyBound _) before
  · exact provider_work_bound _ _ (earlyBound _) before
  · cases exposed with
    | true => exact provider_work_bound _ _ (earlyBound _) before
    | false =>
      apply provider_work_bound _ _ _ before
      intro state
      simpa only [StateT.run, StateT.lift, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
        (encapBound key).mono (show qEncap ≤ providerCost qKeygen qEncap from by unfold providerCost; omega)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.providerCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.providerCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.cfgAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.cfgAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.cfgAt_initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.cfgAt_initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.provider_query_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.provider_query_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.cfgAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.provider_query_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.early_draws]

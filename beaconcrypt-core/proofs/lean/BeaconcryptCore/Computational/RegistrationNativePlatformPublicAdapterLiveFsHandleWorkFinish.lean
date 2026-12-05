-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkFinishAgreement

/-! The complete actual Finish includes preparation, saved-owner agreement, conditional opening and installation, then commits local state over the same reached Word. Its finite source allowance is derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

private theorem agreement_client_queries (authenticated : registration.AuthenticatedResponse) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated).IsTotalQueryBound 10 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client
  apply isTotalQueryBound_bind (n₁ := 9) (n₂ := 1)
  · exact (beacon_entry_queries authenticated).simulateQ_of_step (fun query => by
      simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
        IsTotalQueryBound, isQueryBound_query_iff])
  · intro result
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
      IsTotalQueryBound, isQueryBound_query_iff]

private theorem finish_queries :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (mlSource := source)).IsTotalQueryBound 11 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
  apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 10)
  · exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
  · intro prepared
    cases prepared with
    | finished result => trivial
    | authenticated owner oneTime authenticated =>
      exact (agreement_client_queries authenticated).simulateQ_of_step (fun query => by
        unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift
        exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide))

/-- Eleven literal source steps use explicit conservative preparation, primitive and complete post allowances. -/
def finishCost (qKeygen qEncap : Nat) : Nat := 11 * (256 + trustedCost qKeygen qEncap + finishPostCost)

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
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (qKeygen qEncap : Nat)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
include keygenBound encapBound functional

/-- Every actual handler branch uses only the original primitive resource assumptions at every full state. -/
theorem finish_handler_cost (exposed : Bool) (wire : RegistrationNativeWire.Wire)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((((finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet query).run owners).run env).run before).IsTotalQueryBound
      (256 + trustedCost qKeygen qEncap + finishPostCost) := by
  let cfg := cfgAt configuration target ready prepared
  rcases query with request | ⟨owner, oneTime, query⟩
  · cases request
    exact (finish_prepare_cost cfg.setup index packet owners env before).mono (by omega)
  · cases query with
    | inl query =>
      exact (beacon_driver_cost configuration target ready prepared qKeygen qEncap keygenBound encapBound functional
        exposed rootIndex owner oneTime query owners env before).mono (by omega)
    | inr result =>
      exact (finish_post_cost cfg.setup wire index owner result owners env before).mono (by omega)

/-- Complete actual Finish retains delayed owner/Env commit and the same reached persistent World/cache/provider. -/
theorem finish_observed_cost (exposed : Bool) (wire : RegistrationNativeWire.Wire)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((finishObservedH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet).run before).IsTotalQueryBound
      (finishCost qKeygen qEncap) := by
  unfold finishObservedH
  exact beacon_observed_work_cost _ _
    (fun owners env state => bm_program_cost _ _ 11 (256 + trustedCost qKeygen qEncap + finishPostCost)
      finish_queries (fun query current environment reached =>
        finish_handler_cost configuration target ready prepared qKeygen qEncap keygenBound encapBound functional
          exposed wire rootIndex index packet query current environment reached) owners env state) before

/-- One actual typed Finish has a public bound for every request and complete input state. -/
theorem finish_cost (exposed : Bool) (wire : RegistrationNativeWire.Wire)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((finishH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire rootIndex index packet).run before).IsTotalQueryBound
      (finishCost qKeygen qEncap) := by
  exact run_observed_cost _ _ (fun state =>
    finish_observed_cost configuration target ready prepared qKeygen qEncap keygenBound encapBound functional
      exposed wire rootIndex index packet state) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finishCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finishCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_handler_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_handler_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_observed_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_observed_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_handler_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_prepare_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_driver_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_post_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_observed_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_observed_work_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_handler_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.run_observed_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_observed_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

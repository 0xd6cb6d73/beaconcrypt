-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkFinishOpening

/-! Saved Beacon operands, the actual early provider, journal and persistent root cache retain every reached state. The literal nine-step agreement allowance is derived internally. -/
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

/-- Original Beacon coin forwarding retains its actual reached World and uniform mask. -/
theorem beacon_coins_cost (query : unifSpec.Domain) (before : StateH n source P KemSK) :
    ((beaconCoinsH query).run before).IsTotalQueryBound 64 := by
  exact finish_native_cost _ 64
    (fun state => world_work_cost _ 64 (fun world => effects_cost (.inl query) world) state) before

/-- Saved local scalars make no new classical draw, for every saved owner and current Word. -/
theorem beacon_classical_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK) :
    ((simulateQ beaconCoinsH (Prod.fst <$>
      (RegistrationNativeKemBackend.beaconOther setup owner.prekeyScalar query).run
        ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)).run before).IsTotalQueryBound 0 := by
  simpa only [Nat.zero_mul] using state_program_cost beaconCoinsH _ 0 64
    (by simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero setup owner.prekeyScalar query
          ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩)
    (fun coin state => beacon_coins_cost coin state) before

private theorem primitive_queries (handle : Option Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) handle query).IsTotalQueryBound 1 := by
  rcases query with ⟨request, word⟩
  cases request with
  | convertPublic key | convertSecret role | generate role | dh request | root request =>
    exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
  | encapsulate key => trivial
  | decapsulate ciphertext =>
    cases ciphertext with
    | none => trivial
    | some ciphertext =>
      cases handle with
      | none => trivial
      | some handle =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon]
        apply (isQueryBound_map_iff _ _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2
        exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)

private theorem agreement_step_queries
    (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame).IsTotalQueryBound 1 := by
  cases phase : frame.skeleton <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, phase,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals first
    | trivial
    | split <;> first
      | trivial
      | apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
        · simp [IsTotalQueryBound, isQueryBound_query_iff]
        · intro reply
          first | trivial | cases reply <;> trivial

private theorem reference_drive_queries (fuel : Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame).IsTotalQueryBound fuel := by
  induction fuel generalizing frame with
  | zero => trivial
  | succ fuel ih =>
    have ordinary : (do
        let result ← simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)
        match result with
        | .ok next => RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel next
        | .fail error => pure (.fail error)
        | .div => pure .div).IsTotalQueryBound (fuel + 1) := by
      rw [Nat.add_comm fuel 1]
      apply isTotalQueryBound_bind (n₁ := 1) (n₂ := fuel)
      · exact (agreement_step_queries frame).simulateQ_of_step (fun query => by
          simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift,
            IsTotalQueryBound, isQueryBound_query_iff])
      · intro result
        cases result with
        | ok next => exact ih next
        | fail error => trivial
        | div => trivial
    cases phase : frame.skeleton
    case RootKdf pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
        IsTotalQueryBound, isQueryBound_map_iff, isQueryBound_query_iff]
      omega
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase]
      convert ordinary using 1
      rfl

/-- Literal actual Beacon entry consumes at most its original nine driver iterations. -/
theorem beacon_entry_queries (authenticated : registration.AuthenticatedResponse) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated).IsTotalQueryBound 9 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission
  cases agreement.begin_beacon_agreement authenticated with
  | fail error => trivial
  | div => trivial
  | ok phase => exact reference_drive_queries 9 _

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

/-- Actual classical and indexed provider callbacks use only the original primitive resource forms. -/
theorem beacon_kernel_cost (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime query).run before).IsTotalQueryBound
      (trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  rcases query with (classical | provider) | root
  · exact (beacon_classical_cost cfg.setup owner oneTime classical before).mono (Nat.zero_le _)
  · exact (provider_query_cost configuration target ready prepared exposed (.inr provider) before
      qKeygen qEncap keygenBound encapBound functional).mono (by unfold trustedCost; omega)
  · trivial

/-- The original journal precedes the same bounded ordinary primitive computation. -/
theorem beacon_old_cost (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime query).run owners).run env).run before).IsTotalQueryBound
      (trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  unfold beaconOldH
  simpa only [Nat.zero_add, Nat.one_mul] using bm_bind_cost _ _ 0 (1 * trustedCost qKeygen qEncap)
    (fun _ _ _ => by trivial)
    (fun _ current environment state => bm_base_cost _ _
      (fun observed => lift_observed_cost _ _
        (fun word => state_program_cost _ _ 1 (trustedCost qKeygen qEncap) (primitive_queries (some owner.kemHandle) query)
          (fun request reached => beacon_kernel_cost configuration target ready prepared qKeygen qEncap
            keygenBound encapBound functional exposed owner oneTime request reached) word) observed)
      current environment state) owners env before

/-- Root interception and ordinary routing retain both changing locals and the complete observed Word. -/
theorem beacon_driver_cost (exposed : Bool) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((((beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index query).run owners).run env).run before).IsTotalQueryBound
      (trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  cases query with
  | inl query =>
    exact (bm_base_cost _ 32 (fun state => root_program_cost cfg.setup.hmac index query state) owners env before).mono
      (by unfold trustedCost; omega)
  | inr query =>
    exact beacon_old_cost configuration target ready prepared qKeygen qEncap keygenBound encapBound functional
      exposed owner oneTime query owners env before

/-- Nine original source iterations bound complete actual agreement at every full state. -/
theorem beacon_agreement_cost (exposed : Bool) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run owners).run env).run before).IsTotalQueryBound
      (serverCost qKeygen qEncap) := by
  exact bm_program_cost _ _ 9 (trustedCost qKeygen qEncap) (beacon_entry_queries authenticated)
    (fun query current environment state => beacon_driver_cost configuration target ready prepared qKeygen qEncap
      keygenBound encapBound functional exposed index owner oneTime query current environment state) owners env before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_coins_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_coins_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_classical_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_classical_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_entry_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_entry_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_kernel_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_kernel_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_old_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_old_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_driver_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_driver_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_agreement_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_agreement_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_coins_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_native_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_classical_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_kernel_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.provider_query_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_classical_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_old_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_bind_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_kernel_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_driver_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_old_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_agreement_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_entry_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_driver_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_agreement_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

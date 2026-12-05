-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsFinishPost

/-! Saved-owner agreement retains counted classical coins, the actual stateful provider, original journal-before-primitive order, separate root interception and every reached local/observed Word state. These operations make no CTX hash, selected seal or raw opening. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Each actual classical coin keeps its precharge, counted sampler and current-only mask at zero CTX cost. -/
theorem finish_coin_class (kind : QueryClass) (query : unifSpec.Domain) (before : State n source P KemSK) :
    ((Component.BeaconFinish.beaconCoins query).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa [Component.BeaconFinish.beaconCoins, worldHash] using
    world_class_bound kind (.inl query) before

/-- Arbitrary adaptive classical work retains its actual counted draws and full Word, without consuming any CTX class. -/
theorem finish_coins_program_class (kind : QueryClass) (work : ProbComp A) (before : State n source P KemSK) :
    ((simulateQ Component.BeaconFinish.beaconCoins work).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  have result := state_class_bound (fun _ => False) (servicePredicate kind) Component.BeaconFinish.beaconCoins work 0 0
    (isQueryBoundP_false _ 0) (fun query current => by simpa only [ite_false] using finish_coin_class kind query current) before
  simpa only [Nat.zero_mul] using result

section Configured
variable {I : Type} {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The saved owner supplies the original classical operands and actual optional KEM route in every entering state. -/
theorem finish_kernel_class (kind : QueryClass)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) :
    ((Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime query).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  cases query with
  | inl query => cases query with
    | inl query => exact finish_coins_program_class kind _ before
    | inr query => exact routed_kem_class kind setup selected pairs publicKey challenge exposed (.inr query) before
  | inr query => exact isQueryBoundP_pure _ _ _

/-- The same saved-owner primitive interpreter supports arbitrary adaptive ordinary programs, preserving full results and Word. -/
theorem finish_kernel_program_class (kind : QueryClass)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : State n source P KemSK) :
    ((simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  have result := state_class_bound (fun _ => False) (servicePredicate kind)
    (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work 0 0
    (isQueryBoundP_false _ 0) (fun query current => by
      simpa only [ite_false] using
        (finish_kernel_class setup selected pairs publicKey challenge exposed owner oneTime kind query current)) before
  simpa only [Nat.zero_mul] using result
end Configured

/-- The actual observed-work lift retains both detached local layers and the complete observed Word around its reached result. -/
theorem finish_beacon_base_class (kind : QueryClass)
    (work : StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A)
    (count : Nat) (bounded : ∀ current, (work.run current).IsQueryBoundP (servicePredicate kind) count)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.beaconBase work).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) count := by
  simpa only [Component.BeaconFinish.beaconBase, StateT.run, isQueryBoundP_map_iff] using bounded before

/-- Journal publication precedes its callback and retains the actual Env update with zero CTX requests. -/
theorem finish_agreement_journal_class (kind : QueryClass)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.agreementJournal query).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  exact isQueryBoundP_pure _ _ _

/-- Root interception keeps its original lazy memo and actual observations at zero CTX cost. -/
theorem finish_root_class (kind : QueryClass) (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.beaconRoot hmac index query).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  exact finish_beacon_base_class kind _ 0 (root_query_class kind hmac index query) owners environment before

section Driver
variable {I : Type} {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The ordinary callback keeps journal-before-primitive order and all actual saved-owner and provider states. -/
theorem finish_old_class (kind : QueryClass)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold Component.BeaconFinish.beaconOld
  apply triple_bind_class_bound (servicePredicate kind) _ _ 0 0 (finish_agreement_journal_class kind query)
  intro _journal current localEnv actual
  apply finish_beacon_base_class kind _ 0
  intro reached
  change ((fun result => (result.1, (reached.1, result.2))) <$>
    ((simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run reached.2)).IsQueryBoundP
        (servicePredicate kind) 0
  simpa only [isQueryBoundP_map_iff] using
    finish_kernel_program_class setup selected pairs publicKey challenge exposed owner oneTime kind _ reached.2

/-- The original driver preserves distinct root/ordinary dependent reply ranges and all full local states. -/
theorem finish_driver_class (kind : QueryClass) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime index query).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  cases query with
  | inl query => exact finish_root_class kind setup.hmac index query owners environment before
  | inr query => exact finish_old_class setup selected pairs publicKey challenge exposed owner oneTime kind query owners environment before

/-- Arbitrary adaptive actual driver programs preserve all changing local states and make no CTX query. -/
theorem finish_driver_program_class (kind : QueryClass) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((simulateQ (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime index) work).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  have result := triple_state_class_bound (fun _ => False) (servicePredicate kind)
    (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime index) work 0 0
    (isQueryBoundP_false _ 0) (fun query current localEnv actual => by
      simpa only [ite_false] using
        (finish_driver_class setup selected pairs publicKey challenge exposed owner oneTime kind index query current localEnv actual))
    owners environment before
  simpa only [Nat.zero_mul] using result
end Driver

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_coin_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_coin_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_coins_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_coins_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_beacon_base_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_beacon_base_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_agreement_journal_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_agreement_journal_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_root_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_root_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_old_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_old_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_driver_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_driver_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_driver_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_driver_program_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_coin_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_coins_program_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.routed_kem_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_program_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_root_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_query_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_old_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kernel_program_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_agreement_journal_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_driver_program_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_driver_class]

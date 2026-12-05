-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconKernel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Ordinary Beacon agreement preserves the actual per-call observation list while retaining every original sampler, KEM callback and complete projected Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)




omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

local notation "ByteObs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK
local notation "freeCoins" => RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins

private theorem observed_coin_run (coin : unifSpec.Domain) (before : ByteObs) :
    (simulateQ (observedWord cfg index root exposed) (freeCoins coin)).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (sourceWord cfg index root exposed) (freeCoins coin)).run before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins, simulateQ_spec_query]
  rw [observed_ambient_run, source_word_ambient]
  rfl

/-- The original Beacon sampler produces no root observation and retains the complete observed byte state. -/
theorem observed_beacon_coins_run {Value : Type} (work : ProbComp Value) (before : ByteObs) :
    (simulateQ (observedWord cfg index root exposed) (simulateQ freeCoins work)).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (sourceWord cfg index root exposed) (simulateQ freeCoins work)).run before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind coin next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [observed_coin_run]
      simp only [bind_map_left, map_bind]
      apply bind_congr
      intro actual
      exact ih actual.1 (before.1, actual.2)

variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

private theorem observed_beacon_kem_run
    (query : (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK +
      RegistrationNativeSecretWordKemInterface.WordEncapSpec).Domain) (before : ByteObs) :
    (simulateQ (observedWord cfg index root exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime
        (.inl (.inr query)))).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (sourceWord cfg index root exposed)
          (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime
            (.inl (.inr query)))).run before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query, observedWord]
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq]
  rfl

/-- Every original ordinary Beacon agreement query keeps the original call observation list unchanged. -/
theorem observed_beacon_core_run
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query) (before : ByteObs) :
    (simulateQ (observedWord cfg index root exposed)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query))).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (sourceWord cfg index root exposed)
          (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime)
            (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query))).run before.2 := by
  rcases query with ⟨request, word⟩
  cases request with
  | convertPublic key =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive] using
        observed_beacon_coins_run cfg index root exposed _ before
  | convertSecret role =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive] using
        observed_beacon_coins_run cfg index root exposed _ before
  | generate role =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive] using
        observed_beacon_coins_run cfg index root exposed _ before
  | dh request =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive] using
        observed_beacon_coins_run cfg index root exposed _ before
  | root request => exact False.elim ordinary
  | encapsulate key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        simulateQ_pure, StateT.run_pure, map_pure]
  | decapsulate ciphertext =>
      cases ciphertext with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
            simulateQ_pure, StateT.run_pure, map_pure]
      | some ciphertext =>
          have compared := congrArg (fun work => Prod.map RegistrationAgreementRoot.nativeOption id <$> work)
            (observed_beacon_kem_run cfg index root exposed owner oneTime
              (.inl (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext))) before)
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
            simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] at compared ⊢
          convert compared using 1; rfl

/-- Actual ordinary Beacon agreement retains its call observations and complete projected source state. -/
theorem beacon_core_observed_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((liftObservedH (simulateQ
        (beaconKernelH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query))).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive cfg.setup owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query))).run
            (projectObserved cfg.setup.source root before) := by
  rw [observed_beacon_core_run cfg index root exposed owner oneTime query ordinary]
  have compared := congrArg (fun work => (fun result =>
    (result.1, ((projectObserved cfg.setup.source root before).1, result.2))) <$> work)
    (beacon_core_source cfg index root exposed owner oneTime query ordinary before.2)
  simp only [liftObservedH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    projectObserved] at compared ⊢
  convert compared using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_coins_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_coins_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_core_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_core_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_core_observed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_core_observed_source

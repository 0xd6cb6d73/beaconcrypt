-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsNativeSource
/-! The private KEM callback compares the identical original symbolic provider in both modes, retaining every initial pool phase and exact ordinary sampler. No interpretation of hidden KEM outputs is needed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

private theorem pin_coins_apply {Value : Type} (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)
    (work : ProbComp Value) (cache : RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
      (PqxdhCorrelatedExpand.rootCoins work) cache = (fun value => (value, cache)) <$> work :=
  pin_coins index pinned work cache

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- Every actual private provider operation projects to the exact original pinned symbolic compiler branch. -/
theorem kem_leaf_source (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK +
      RegistrationNativeSecretWordKemInterface.WordEncapSpec).Domain)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((kemProviderH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed (.inr query)).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
          cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
        (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
          (.inr (.inl (.inl (.inr query))))).run (projW cfg.setup.source pinned before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  rcases query with pool | key
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument,
      RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation,
      RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update,
      kemProviderH, providerWorkH, StateT.run, cells, simulateQ_map, coins_eval,
      map_apply, pin_coins_apply, Functor.map_map, Prod.map_def, id_eq, projW, renderWord]
  · cases exposed <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument,
      RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation,
      RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update,
      kemProviderH, Bool.false_eq_true, ite_false, ite_true, providerWorkH, StateT.run, cells,
      simulateQ_map, coins_eval, map_apply, lift_apply, pin_coins_apply, Functor.map_map, Prod.map_def,
      id_eq, projW, renderWord]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.kem_leaf_source

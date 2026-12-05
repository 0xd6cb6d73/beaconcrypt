-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRetentionSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsAuthLift
/-! Current side callbacks use the original observed native Get/Put, stored-pin selection and platform reservation. Metadata updates keep their actual native masks; reservation retains its separate platform state without introducing a native mask. -/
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
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before
private theorem pin_apply {n : Nat} {m : Type → Type} [Monad m] [LawfulMonad m]
    (coins : QueryImpl unifSpec m) (before : RegistrationServerFrontendCompiler.State n) :
    (RegistrationNativePlatformSourceBuild.pin coins) before = pure (.ok (.Some before.pin), before) :=
  RegistrationNativePlatformSourceBuild.pin_exact coins before

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- The original observed native getter preserves observations and masks only the native uniform coordinate. -/
theorem observed_get_run (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (observedWord cfg index pinned exposed (.inl (.inl .get))).run before =
      pure (RegistrationNativeKemServerState.mask before.2.1.1.1, (before.1, byteMask before.2)) := by
  rw [observed_ambient_run, ← source_word_ambient cfg index pinned exposed (.inl .get) before.2, source_get_run]
  simp only [map_pure]

/-- The original observed native setter retains platform and all private suffixes with the original native mask. -/
theorem observed_put_run (after : RegistrationNativeKemServerState.State n source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (observedWord cfg index pinned exposed (.inl (.inl (.put after)))).run before =
      pure ((), (before.1, (((RegistrationNativeKemServerState.mask after, before.2.1.1.2), before.2.1.2), before.2.2))) := by
  rw [observed_ambient_run, ← source_word_ambient cfg index pinned exposed (.inl (.put after)) before.2, source_put_run]
  simp only [map_pure]

/-- Original observed Get/Put modifications preserve observations, external platform and private state through both masks. -/
theorem observed_modify_run (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (simulateQ (observedWord cfg index pinned exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify change)).run before =
      pure ((), (before.1, (((RegistrationNativeKemServerState.mask
        (change (RegistrationNativeKemServerState.mask before.2.1.1.1)), before.2.1.1.2), before.2.1.2), before.2.2))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [observed_get_run cfg index pinned exposed before]
  simp only [pure_bind]
  rw [observed_put_run cfg index pinned exposed]
  rfl

/-- Actual pin selection is the original stored-pin callback with its complete state and final native mask. -/
theorem byte_pin_run (before : StateB n source P KemSK) :
    (byteAmbient cfg (.inr .pin)).run before =
      pure (.ok (.Some before.1.1.1.server.pin), byteMask before) := by
  simp only [byteAmbient, ambientB, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, RegistrationNativePlatformPackedState.pack,
    StateT.run, pin_apply, map_apply, pure_apply, map_pure, byteMask]
  rfl

/-- Actual platform reservation forwards the identical sampler and retains the full native state without a native mask. -/
theorem reserve_source (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((platformWorkH cfg.reserveRegistration).run before) =
      (byteAmbient cfg (.inr .reserve)).run (projW cfg.setup.source pinned before) := by
  simp only [platformWorkH, nativeWorkH, StateT.run, cells, simulateQ_map, coins_eval, Functor.map_map,
    byteAmbient, ambientB, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPackedState.pack, lift_apply, map_apply, projW, renderWord, Prod.map_def, id_eq]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_get_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_get_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_put_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_put_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_modify_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_modify_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_pin_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_pin_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.reserve_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.reserve_source

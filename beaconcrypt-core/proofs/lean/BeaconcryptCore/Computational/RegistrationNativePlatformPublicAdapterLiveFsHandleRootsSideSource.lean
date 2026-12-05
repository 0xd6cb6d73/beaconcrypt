-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsSideNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsSide
/-! The actual Current side queries project their original replies, observations and complete Word state. Literal view, tick, pin, authentication and platform reservation retain their own source state boundaries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The original call observations and full byte Word state are interpreted without exposing the source root map. -/
noncomputable def projectObserved (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (pinned : PqxdhSecretInputKdf.RootOutput) (before : List (Option Handle) × StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK :=
  (toObs (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto pinned)) before.1,
    projW crypto pinned before.2)

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Every actual Current side callback projects to its original observed Word value operation with all reached state retained. -/
theorem server_side_observed_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((serverSideH cfg.setup cfg.reserveRegistration query).run before) =
      (simulateQ (observedWord cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value query)).run
          (projectObserved cfg.setup.source pinned before) := by
  cases query with
  | view =>
      simp only [serverSideH, lift_observed_run, StateT.run_bind, get_native_run, pure_bind,
        StateT.run_pure, map_pure, simulateQ_pure, projectObserved,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
        simulateQ_map, simulateQ_spec_query, StateT.run_map, Prod.map_def, id_eq]
      rfl
  | tick =>
      simp only [serverSideH, lift_observed_run, StateT.run_bind, get_native_run, put_native_run,
        pure_bind, map_pure, simulateQ_pure, projectObserved,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value, observed_modify_run, Prod.map_def, id_eq]
      rfl
  | pin =>
      simp only [serverSideH, lift_observed_run, StateT.run_bind, get_native_run, pure_bind,
        StateT.run_pure, map_pure, simulateQ_pure, projectObserved,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
        simulateQ_spec_query, Prod.map_def, id_eq]
      rfl
  | authenticate pin packet =>
      have compared := congrArg (fun work => (fun result =>
        (result.1, ((projectObserved cfg.setup.source pinned before).1, result.2))) <$> work)
        (ambient_authenticate_render cfg pinned pin packet before.2)
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query]
      rw [observed_ambient_run]
      simp only [serverSideH, lift_observed_run, simulateQ_map, Functor.map_map, projectObserved,
        Prod.map_def, id_eq] at compared ⊢
      convert compared using 1
      rfl
  | reserve  =>
      have compared := congrArg (fun work => (fun result =>
        (result.1, ((projectObserved cfg.setup.source pinned before).1, result.2))) <$> work)
        (reserve_source cfg pinned before.2)
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query]
      rw [observed_ambient_run]
      simp only [serverSideH, lift_observed_run, simulateQ_map, Functor.map_map, projectObserved,
        Prod.map_def, id_eq] at compared ⊢
      convert compared using 1
      rfl


/-- Every concrete side query preserves the exact private source map while projecting its original observed Word callback. -/
theorem server_side_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((serverSideH cfg.setup cfg.reserveRegistration query).run before) =
      (sourceCurrent cfg index pinned exposed (.inr query)).run
        (projectReference cfg.setup.source pinned before) := by
  rw [source_current_boundary_run]
  have rest : (projectReference cfg.setup.source pinned before).2 =
      projectObserved cfg.setup.source pinned before := rfl
  rw [rest, ← server_side_observed_source cfg index pinned exposed query before]
  simp only [Functor.map_map, Prod.map_def, id_eq, projectReference, projectObserved]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro actual supported
  have framed := server_side_frame cfg.setup cfg.reserveRegistration query before actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
  have roots : sourceRoots cfg.setup.source pinned actual.2.2.1.1 =
      sourceRoots cfg.setup.source pinned before.2.1.1 :=
    congrArg (fun values : Key → Handle => fun key =>
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source pinned) (values key)).bytes)
      framed.roots
  simp only [roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_observed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_observed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_side_source

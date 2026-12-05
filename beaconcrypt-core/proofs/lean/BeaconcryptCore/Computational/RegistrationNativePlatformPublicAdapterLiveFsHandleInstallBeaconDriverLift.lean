-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconDriverSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallServiceFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Actual Beacon driver queries project the complete source table, local owners and journal, observations and Word state. The ordinary and root cases use their concrete source leaves and preserve the original root snapshot boundary. -/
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



variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)



omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

local notation "HState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)
local notation "BState" => ((RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
  RegistrationNativeBeaconFrontend.State source) × EnvH) ×
  (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)


/-- The actual ordinary driver derives the unchanged source root table from its concrete persistent frame. -/
theorem beacon_driver_old_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query) (before : HState) :
    Prod.map id (projectBeaconState cfg root) <$> simulateQ (cells cfg root)
      ((beaconDriverFlatH cfg index exposed owner oneTime (.inr query)).run before) =
      (beaconDriverFlatB cfg index root exposed owner oneTime (.inr query)).run (projectBeaconState cfg root before) := by
  rw [beacon_flat_h_run, source_beacon_driver_old_run cfg index root exposed owner oneTime query ordinary]
  simp only [projectBeaconState]
  rw [← beacon_old_source cfg index root exposed owner oneTime query ordinary before.1.1 before.1.2 before.2]
  simp only [beaconDriverH, simulateQ_map, Functor.map_map, Prod.map_def, id_eq]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro actual supported
  have frame := beacon_old_frame cfg exposed owner oneTime query before.1.1 before.1.2 before.2 actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
  have roots := frame_source_roots cfg.setup.source root before.2.2 actual.2.2 frame
  simp only [projectBeaconState, roots]

/-- The actual root driver keeps the original unmasked pre-leaf snapshot and every local source field. -/
theorem beacon_driver_root_source
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request) (before : HState)
    (prior : InvW cfg.setup.hmac before.2.2) :
    Prod.map id (projectBeaconState cfg root) <$> simulateQ (cells cfg root)
      ((beaconDriverFlatH cfg index exposed owner oneTime (.inl selected)).run before) =
      (beaconDriverFlatB cfg index root exposed owner oneTime (.inl selected)).run (projectBeaconState cfg root before) := by
  rw [beacon_flat_h_run, source_beacon_driver_root_run]
  have compared := congrArg (fun work => (fun result =>
    (result.1.1.1, (((result.2.1, result.1.1.2), result.1.2), result.2.2))) <$> work)
    (beacon_root_source cfg index root exposed owner oneTime before.1.1 before.1.2 selected before.2 prior)
  simp only [simulateQ_map, Functor.map_map, projectBeaconState, projectReference, projectObserved,
    Prod.map_def, id_eq] at compared ⊢
  convert compared using 1

/-- Each actual allowed Beacon driver query compares the complete original source interpretation. -/
theorem beacon_driver_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed query) (before : HState)
    (prior : InvW cfg.setup.hmac before.2.2) :
    Prod.map id (projectBeaconState cfg root) <$> simulateQ (cells cfg root)
      ((beaconDriverFlatH cfg index exposed owner oneTime query).run before) =
      (beaconDriverFlatB cfg index root exposed owner oneTime query).run (projectBeaconState cfg root before) := by
  cases query with
  | inl selected => exact beacon_driver_root_source cfg index root exposed owner oneTime selected before prior
  | inr selected => exact beacon_driver_old_source cfg index root exposed owner oneTime selected allowed before

/-- Actual Beacon driver queries preserve the full private invariant before any outer local commit. -/
theorem beacon_driver_inv
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) (before : HState)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query × HState)
    (prior : InvW cfg.setup.hmac before.2.2)
    (supported : result ∈ support ((beaconDriverFlatH cfg index exposed owner oneTime query).run before)) :
    InvW cfg.setup.hmac result.2.2.2 := by
  rw [beacon_flat_h_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  cases query with
  | inl selected =>
      simp only [beaconDriverH, beacon_base_run, support_map] at first
      obtain ⟨reached, next, rfl⟩ := first
      exact program_inv cfg.setup.hmac index selected before.2 reached prior next
  | inr selected =>
      exact referenceFrame_inv cfg.setup.hmac before.2.2 actual.2.2 prior
        (beacon_old_frame cfg exposed owner oneTime selected before.1.1 before.1.2 before.2 actual first)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_old_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_old_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_driver_inv

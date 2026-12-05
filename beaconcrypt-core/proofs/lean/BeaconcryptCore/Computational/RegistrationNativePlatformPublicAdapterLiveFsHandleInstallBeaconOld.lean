-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Ordinary Beacon agreement appends only its original local request journal and retains the source owner, observation list and complete reached Word state before the outer Finish commit. -/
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


/-- The actual ordinary Beacon callback keeps its local journal and original observed source execution. -/
theorem beacon_old_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime query).run
        owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged cfg.setup owner oneTime query).run
          owners).run environment)).run (projectObserved cfg.setup.source root before) := by
  have compared := congrArg (fun work => (fun result =>
    (((result.1, owners), {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), result.2)) <$> work)
    (beacon_core_observed_source cfg index root exposed owner oneTime query ordinary before)
  simpa only [beaconOldH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_pure_comp, pure_bind, map_pure,
    beacon_base_run, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using compared

/-- Actual ordinary Beacon journaling and backend work retain the persistent reference fields before outer commit. -/
theorem beacon_old_frame
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime query).run
        owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  simp only [beaconOldH, StateT.run_bind, StateT.run_lift, StateT.run_modify,
    bind_pure_comp, pure_bind, map_pure, beacon_base_run, lift_observed_run,
    StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact beacon_kernel_program_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)
    before.2 actual first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_old_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_old_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_old_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_old_frame

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInitialProduction
/-! Physical installation and local phase publication keep their original frontend associations and complete observed source state. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

theorem beacon_phase_source (publicIndex : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconPhaseH publicIndex phase).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
          (RegistrationNativeBeaconFrontend.updatePhase publicIndex phase)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet _)).run owners).run environment)).run
            (projectObserved cfg.setup.source root before) := by
  apply frontend_source_of_safe cfg index root exposed _ _ ?_ owners environment before
  intro current localEnv
  trivial

theorem beacon_install_base_source (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconBaseH (liftObservedH (beaconInstallKernelH owner shell kernel))).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
          (RegistrationNativeBeaconFrontend.effect
            (.inr (.installBeacon owner shell (.known (renderKernel cfg.setup.source root kernel)))))
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _)).run owners).run environment)).run
            (projectObserved cfg.setup.source root before) := by
  have sourceRun :
      (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (n := n) (KemSK := KemSK) (E := E)
        (RegistrationNativeBeaconFrontend.effect
          (.inr (.installBeacon owner shell (.known (renderKernel cfg.setup.source root kernel)))))
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _)).run owners).run environment) =
      (fun value => ((value, owners), environment)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld
          (.inr (.installBeacon owner shell (.known (renderKernel cfg.setup.source root kernel)))) := by
    rfl
  rw [sourceRun]
  have compared := congrArg (fun work => (fun result => (((result.1, owners), environment), result.2)) <$> work)
    (observed_beacon_install_source cfg index root exposed owner shell kernel before)
  simp only [beaconBaseH, StateT.run_lift, bind_pure_comp, StateT.run_map, simulateQ_map,
    Functor.map_map, Prod.map_def, id_eq] at compared ⊢
  exact compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_phase_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_phase_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_base_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_base_source

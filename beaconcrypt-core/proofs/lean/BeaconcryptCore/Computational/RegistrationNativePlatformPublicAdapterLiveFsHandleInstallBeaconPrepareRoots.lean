-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconClientBody
/-! Complete preparation keeps the private root table while retaining every returned local owner and journal and the actual reached World. This is the rooted interface consumed by the literal Finish client. -/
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

theorem prepare_finish_rooted_source (publicIndex : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root result.2.2.1.1), result.1.1.2), result.1.2),
      projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
        ((((prepareFinishH cfg.setup publicIndex packet).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((((fun prepared => (prepared, sourceRoots cfg.setup.source root before.2.1.1)) <$>
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare cfg.setup publicIndex packet).run
            owners).run environment))).run (projectObserved cfg.setup.source root before) := by
  have compared := congrArg (fun work => (fun result =>
    ((((result.1.1.1, sourceRoots cfg.setup.source root before.2.1.1), result.1.1.2), result.1.2), result.2)) <$> work)
    (prepare_finish_source cfg index root exposed owners environment before publicIndex packet)
  have stable :
      (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root result.2.2.1.1), result.1.1.2), result.1.2),
        projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
          ((((prepareFinishH cfg.setup publicIndex packet).run owners).run environment).run before) =
      (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root before.2.1.1), result.1.1.2), result.1.2),
        projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
          ((((prepareFinishH cfg.setup publicIndex packet).run owners).run environment).run before) := by
    rw [← bind_pure_comp, ← bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro actual supported
    have frame := prepare_finish_frame (cfg := cfg) (owners := owners) (environment := environment) (before := before)
      publicIndex packet actual (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
    rw [frame_source_roots cfg.setup.source root before.2 actual.2.2 frame]
  apply stable.trans
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_finish_rooted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_finish_rooted_source

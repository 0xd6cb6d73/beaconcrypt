-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriverSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsAgreementFrame
/-! Ordinary actual Server driver queries preserve the current reference map and call observations while projecting to the original root-reference source interpreter and its complete Word state. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- Every actual ordinary Server driver query projects the exact current source map, call observations and full reached Word state. -/
theorem server_driver_old_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index (.inr query)).run before) =
      (sourceDriver cfg index pinned exposed (.inr query)).run (projectReference cfg.setup.source pinned before) := by
  rw [source_driver_old_run cfg index pinned exposed query ordinary]
  change _ = (fun result => (result.1, ((projectReference cfg.setup.source pinned before).1,
    ((projectReference cfg.setup.source pinned before).2.1, result.2)))) <$>
      (simulateQ (sourceWord cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks query)).run
          (projW cfg.setup.source pinned before.2)
  rw [← server_old_source cfg index pinned exposed query ordinary before.2]
  simp only [serverDriverH, liftObservedH, StateT.run, simulateQ_map, Functor.map_map,
    Prod.map_def, id_eq, projectReference]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro actual supported
  have framed := server_old_frame cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query before.2 actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
  have roots : sourceRoots cfg.setup.source pinned actual.2.1.1 =
      sourceRoots cfg.setup.source pinned before.2.1.1 :=
    congrArg (fun values : Key → RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle =>
      fun key => (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot cfg.setup.source pinned) (values key)).bytes)
      framed.roots
  simp only [roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_old_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_old_source

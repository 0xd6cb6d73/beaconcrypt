-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Saved-owner Beacon classical samplers use the same original program on both sides. Each actual masked World coin callback retains the complete projected source state. -/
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


/-- Every actual owner-local Beacon sampler keeps its original coin program and complete projected Word state. -/
theorem beacon_coins_source {Value : Type} (work : ProbComp Value) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ beaconCoinsH work).run before) =
      (simulateQ (sourceWord cfg index root exposed)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins work)).run
          (projW cfg.setup.source root before) := by
  rw [← QueryImpl.simulateQ_compose, QueryImpl.simulateQ_mapStateTBase_run]
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (projW cfg.setup.source root) _ work before
  intro coin current
  simpa only [QueryImpl.apply_compose, QueryImpl.mapStateTBase, StateT.run, StateT.mk, RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins,
    simulateQ_spec_query, beaconCoinsH, sourceWord] using coin_leaf_source cfg index root exposed coin current

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_coins_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_coins_source

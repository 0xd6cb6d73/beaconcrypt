-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Flattening the actual Beacon local owners, journal and observed persistent state keeps the original source root table only in the mathematical projection. The source driver remains the original reference interpreter over the unchanged observed Word compiler. -/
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

/-- The original owner and journal locals remain separate from the reached observed persistent state. -/
noncomputable def beaconDriverFlatH :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (StateT HState (OracleComp CellSpec)) :=
  (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index).flattenStateT.flattenStateT

/-- The original reference driver keeps its private mathematical table above the actual owner-local source AST. -/
noncomputable def beaconDriverSource :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.WordM
          (n := n) (mlSource := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State))) :=
  fun query => RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source cfg.setup
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index owner oneTime (.inl query)

/-- The original observed pinned Word compiler realizes the unchanged reference driver over every local state layer. -/
noncomputable def beaconDriverFlatB :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (StateT BState ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
    (beaconDriverSource cfg index owner oneTime).flattenStateT.flattenStateT (observedWord cfg index root exposed)

/-- The source table is read from the reached persistent root map, with the original owner and journal locals retained. -/
noncomputable def projectBeaconState (before : HState) : BState :=
  (((sourceRoots cfg.setup.source root before.2.2.1.1, before.1.1), before.1.2),
    projectObserved cfg.setup.source root before.2)

/-- Actual flattening changes only the association of the owner-local execution result. -/
theorem beacon_flat_h_run
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) (before : HState) :
    (beaconDriverFlatH cfg index exposed owner oneTime query).run before =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        ((((beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index query).run
          before.1.1).run before.1.2).run before.2) := by
  simp only [beaconDriverFlatH, QueryImpl.flattenStateT, StateT.run, StateT.mk, map_apply, Functor.map_map, Prod.map_def, id_eq]

/-- Source flattening retains the returned private table, both local states and complete observed byte state. -/
theorem beacon_flat_b_run
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) (before : BState) :
    (beaconDriverFlatB cfg index root exposed owner oneTime query).run before =
      (fun result => (result.1.1.1.1, (((result.1.1.1.2, result.1.1.2), result.1.2), result.2))) <$>
        (simulateQ (observedWord cfg index root exposed)
          ((((beaconDriverSource cfg index owner oneTime query).run before.1.1.1).run before.1.1.2).run before.1.2)).run before.2 := by
  simp only [beaconDriverFlatB, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack,
    QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, map_apply, simulateQ_map,
    Functor.map_map, Prod.map_def, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.projectBeaconState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.projectBeaconState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_b_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_b_run

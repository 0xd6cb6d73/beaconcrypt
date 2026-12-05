-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconDriverProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Whole Beacon driver runs retain each original local state layer under product-state flattening. These run equations expose the actual and source programs for later Finish composition without dropping their returned fields. -/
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


omit primitives in
private theorem flatten_two_program_run {J S T U Value : Type} {spec : OracleSpec J}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl spec (StateT S (StateT T (StateT U m))))
    (work : OracleComp spec Value) (s : S) (t : T) (u : U) :
    (simulateQ implementation.flattenStateT.flattenStateT work).run ((s, t), u) =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        (((simulateQ implementation work).run s).run t).run u := by
  simp only [simulateQ_flattenStateT_run, bind_pure_comp, StateT.run_map, Functor.map_map]

/-- Whole actual Beacon driver flattening retains both original local poststates and observed persistent state. -/
theorem beacon_flat_h_program_run {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) (before : HState) :
    (simulateQ (beaconDriverFlatH cfg index exposed owner oneTime) work).run before =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index) work).run
          before.1.1).run before.1.2).run before.2) := by
  exact flatten_two_program_run _ work before.1.1 before.1.2 before.2

/-- Whole original source-driver flattening retains its returned root table and every reached local and byte state. -/
theorem beacon_flat_b_program_run {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) (before : BState) :
    (simulateQ (beaconDriverFlatB cfg index root exposed owner oneTime) work).run before =
      (fun result => (result.1.1.1.1, (((result.1.1.1.2, result.1.1.2), result.1.2), result.2))) <$>
        (simulateQ (observedWord cfg index root exposed)
          ((((simulateQ (beaconDriverSource cfg index owner oneTime) work).run before.1.1.1).run before.1.1.2).run before.1.2)).run before.2 := by
  have compared := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    (beaconDriverSource cfg index owner oneTime).flattenStateT.flattenStateT
    (observedWord cfg index root exposed) work before.1 before.2
  rw [flatten_two_program_run] at compared
  have paired := congrArg (fun computation => (fun result => (result.1.1, (result.1.2, result.2))) <$> computation) compared
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.mk.eta, id_map', beaconDriverFlatB] using paired.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_b_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_b_program_run

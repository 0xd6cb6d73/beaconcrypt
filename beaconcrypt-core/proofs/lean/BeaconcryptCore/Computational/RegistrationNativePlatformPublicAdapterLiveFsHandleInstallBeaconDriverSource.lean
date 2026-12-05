-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconDriverLenses
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! The original Beacon reference driver retains the private source table, local owners and journal, call observations and complete pinned Word state. Ordinary queries leave the table unchanged and root queries retain their original unmasked leaf snapshot. -/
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

omit primitives in
private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

omit primitives in
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

omit primitives in
private theorem modify_apply {S : Type} {m : Type → Type} [Monad m]
    (f : S → S) (before : S) : (modify f : StateT S m Unit) before = pure ((), f before) := rfl

omit primitives in
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

local notation "HState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)
local notation "BState" => ((RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
  RegistrationNativeBeaconFrontend.State source) × EnvH) ×
  (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)


/-- Original ordinary Beacon driver queries retain the private source root table around the exact logged callback. -/
theorem source_beacon_driver_old_run
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query) (before : BState) :
    (beaconDriverFlatB cfg index root exposed owner oneTime (.inr query)).run before =
      (fun result => (result.1.1.1, (((before.1.1.1, result.1.1.2), result.1.2), result.2))) <$>
        (simulateQ (observedWord cfg index root exposed)
          (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged cfg.setup owner oneTime query).run
            before.1.1.2).run before.1.2)).run before.2 := by
  rw [beacon_flat_b_run]
  rcases query with ⟨request, word⟩
  cases request <;> try cases ordinary
  all_goals
    simp only [beaconDriverSource, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source,
      QueryImpl.mapStateTBase, StateT.run, StateT.mk,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source, QueryImpl.add_apply_inr,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track,
      simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq]

/-- The original unmasked Beacon root Word query is exactly the checked pinned root leaf. -/
theorem source_beacon_root_word_run (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : StateB n source P KemSK) :
    (sourceWord cfg index root exposed (.inr (.inl (.inr (request, word))))).run before =
      (byteLeaf cfg.setup.hmac index root request word).run before := by
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel] using
    source_core_root_run cfg index root exposed request word before

/-- The original unmasked root query retains precisely its guarded root observation and complete reached byte state. -/
theorem observed_beacon_root_word_run (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (observedWord cfg index root exposed (.inr (.inl (.inr (request, word))))).run before =
      (fun result => (result.1,
        ((if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.1 ++ [result.1] else before.1), result.2))) <$>
        (byteLeaf cfg.setup.hmac index root request word).run before.2 := by
  rw [observedWord, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord,
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.wordRootQuery, StateT.run, bind_pure_comp,
    simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq]
  have compared := congrArg (fun (work : ProbComp (core.option.Option PqxdhBeaconPhase2Preparation.Word32 × StateB n source P KemSK)) => (fun result => (result.1,
    ((if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.1 ++ [result.1] else before.1), result.2))) <$> work)
    (source_beacon_root_word_run cfg index root exposed request word before.2)
  simp only [StateT.run] at compared
  convert compared using 1

/-- The original Beacon reference root branch is the same unmasked pinned leaf with its exact local state and private table update. -/
theorem source_beacon_driver_root_run
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request) (before : BState) :
    (beaconDriverFlatB cfg index root exposed owner oneTime (.inl selected)).run before =
      (fun result => (result.1, (((result.2.1, before.1.1.2), before.1.2), result.2.2))) <$>
        (byteRootProgram cfg.setup.hmac index root selected).run (before.1.1.1, before.2) := by
  rw [beacon_flat_b_run]
  simp only [beaconDriverSource, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source, QueryImpl.add_apply_inl,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.source,
    simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.logged,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    bind_apply, lift_apply, modify_apply, pure_bind,
    RegistrationWorldAgreement.recorded, List.append_nil,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    byteRootProgram]
  have compared := congrArg (fun (work : ProbComp (core.option.Option PqxdhBeaconPhase2Preparation.Word32 ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK))) =>
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.present result.1,
      (((RegistrationNativePlatformPublicAdapterArchivalRootReference.record selected.1 selected.2 result.1 before.1.1.1,
        before.1.1.2), before.1.2), result.2))) <$> work)
    (observed_beacon_root_word_run cfg index root exposed
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) selected.2 before.2)
  simp only [StateT.run, Functor.map_map] at compared
  convert compared using 1
  · rfl
  · congr 1
    funext actual
    cases actual.1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_driver_old_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_driver_old_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_root_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_root_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_root_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_root_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_driver_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_driver_root_run

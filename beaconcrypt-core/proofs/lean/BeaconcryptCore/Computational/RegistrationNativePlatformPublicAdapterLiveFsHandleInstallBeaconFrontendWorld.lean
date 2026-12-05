-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconAdvanceWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Finish preparation and record ASTs use their actual coin and hash leaves, while rejection uses physical owner advancement. This restricted source transport preserves every observation and complete byte state without claiming unsupported capability cases. -/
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



/-- These original World queries cover certified preparation, record work and physical phase advancement. -/
def FinishWorldAllowed : (PqxdhRecordLiftInterface.EnvEffects n).Domain → Prop
  | .inl _ => True
  | .inr (.hash _) => True
  | .inr (.advanceOwner _ _) => True
  | _ => False

/-- Each supported frontend World leaf reaches its original observed Word source operation with the complete projected state. -/
theorem frontend_world_source (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (allowed : FinishWorldAllowed query) (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((liftObservedH (finishNativeH (worldWorkH (effectsH query)))).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld query)).run
          (projectObserved cfg.setup.source root before) := by
  cases query with
  | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, simulateQ_spec_query]
      rw [observed_ambient_run]
      have compared := congrArg (fun work => (fun result =>
        (result.1, ((projectObserved cfg.setup.source root before).1, result.2))) <$> work)
        (ambient_coin_render cfg root coin before.2)
      simp only [lift_observed_run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
        projectObserved] at compared ⊢
      convert compared using 1
      rfl
  | inr capability =>
      cases capability with
      | hash bytes =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, simulateQ_spec_query]
          rw [observed_ambient_run]
          have compared := congrArg (fun work => (fun result =>
            (result.1, ((projectObserved cfg.setup.source root before).1, result.2))) <$> work)
            (ambient_hash_render cfg root bytes before.2)
          simp only [lift_observed_run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
            projectObserved] at compared ⊢
          convert compared using 1
          rfl
      | advanceOwner owner phase => exact observed_advance_owner_source cfg index root exposed owner phase before
      | peerPresent _ | ownerPresent _ | appendOwner _ _ _ | installServer _ _ _ | installBeacon _ _ _ => exact False.elim allowed

/-- Every certified World frontend program retains its exact source replies, observations and complete projected Word state. -/
theorem frontend_world_program_source {Value : Type}
    (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Value)
    (allowed : work.AllQueriesSatisfy FinishWorldAllowed)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query)))) work).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld work)).run
          (projectObserved cfg.setup.source root before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← frontend_world_source cfg index root exposed query head before, bind_map_left]
      exact bind_congr (fun actual => ih actual.1 (tail actual.1) actual.2)

omit primitives in
/-- Every actual World frontend leaf retains persistent roots, token references, cache and immutable receipts. -/
theorem frontend_world_frame (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((liftObservedH (finishNativeH (worldWorkH (effectsH query)))).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  simp only [liftObservedH, finishNativeH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact referenceFrame_trans _ _ _ (world_frame _ before.2 actual first) (mask_frame actual.2)

omit primitives in
/-- Every actual adaptive World frontend program retains its complete persistent private reference frame. -/
theorem frontend_world_program_frame {Value : Type}
    (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query)))) work).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact referenceFrame_refl before.2
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact referenceFrame_trans _ _ _ (frontend_world_frame query before actual first)
        (ih actual.1 actual.2 result rest)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.FinishWorldAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.FinishWorldAllowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_world_program_frame

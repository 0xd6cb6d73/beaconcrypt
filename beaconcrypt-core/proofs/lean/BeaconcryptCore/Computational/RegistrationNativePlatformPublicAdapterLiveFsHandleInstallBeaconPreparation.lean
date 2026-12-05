-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconPreparationLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Complete actual Finish preparation keeps the original owner lookup, phase move, mandatory authentication and every abort/failure branch. The original saved owner and local journal remain available before the persistent commit. -/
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
variable (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
variable (before : List (Option Handle) × StateH n source P KemSK)

private theorem finished_rejected_source (reply : RustM (Option Pqxdh.Bytes)) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished (mlSource := source)) <$>
        beaconRejectedH owner reply).run owners).run environment).run before)) =
      (simulateQ (observedWord cfg index root exposed)
        (((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished (mlSource := source)) <$>
          RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
            (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply)
            (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply)).run owners).run environment))).run
              (projectObserved cfg.setup.source root before) := by
  have compared := congrArg (fun work => (fun result =>
    ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.finished (mlSource := source)) result.1.1.1,
      result.1.1.2), result.1.2), result.2)) <$> work)
    (beacon_rejected_source cfg index root exposed owner reply owners environment before)
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using compared

/-- Actual authentication choice preserves every failure, divergence and negative abort with the original saved owner. -/
theorem prepare_choice_source (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((prepareChoiceH owner oneTime reply).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.choice owner oneTime reply).run owners).run environment)).run
          (projectObserved cfg.setup.source root before) := by
  cases reply with
  | fail failure => exact finished_rejected_source cfg index root exposed owner owners environment before (.fail failure)
  | div => exact finished_rejected_source cfg index root exposed owner owners environment before .div
  | ok answer =>
      cases answer with
      | Err failed => exact finished_rejected_source cfg index root exposed owner owners environment before (.ok none)
      | Ok authenticated =>
          simp only [prepareChoiceH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.choice,
            StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]

/-- The full active prefix keeps the local terminal phase move, mandatory authentication and original choice on every result. -/
theorem prepare_active_source (publicIndex : Nat) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((prepareActiveH cfg.setup publicIndex owner oneTime pending aborted packet).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.active cfg.setup
          publicIndex owner oneTime pending aborted packet).run owners).run environment)).run
            (projectObserved cfg.setup.source root before) := by
  simp only [prepareActiveH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.active,
    StateT.run_bind, simulateQ_bind, map_bind]
  rw [← prepare_prefix_source cfg index root exposed publicIndex pending aborted packet owners environment before, bind_map_left]
  exact bind_congr (fun actual => prepare_choice_source cfg index root exposed owner oneTime
    actual.1.1.2 actual.1.2 actual.2 actual.1.1.1)

/-- Complete actual preparation preserves missing owners, inactive phases, native aborted-state failures and every active continuation. -/
theorem prepare_finish_source (publicIndex : Nat) (packet : Option registration.ResponsePacket) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((prepareFinishH cfg.setup publicIndex packet).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare cfg.setup publicIndex packet).run
          owners).run environment)).run (projectObserved cfg.setup.source root before) := by
  simp only [prepareFinishH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[publicIndex]? with
  | none => simp only [StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]
  | some saved =>
      simp only
      cases phase : saved.phase with
      | fresh | freshWithCoins scalar | established completed | aborted control =>
          simp only [StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]
      | initSent pending scalar =>
          simp only
          cases terminal : pending.aborted_state with
          | fail failure | div =>
              simp only [StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]
          | ok aborted =>
              simp only
              exact prepare_active_source cfg index root exposed saved scalar owners environment before publicIndex pending aborted packet

omit primitives in
/-- Every actual authentication choice retains the private reference frame through pure acceptance or mandatory physical abort. -/
theorem prepare_choice_frame (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((prepareChoiceH owner oneTime reply).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  cases reply with
  | fail failure | div =>
      simp only [prepareChoiceH, StateT.run_map, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact beacon_rejected_frame owner _ owners environment before actual first
  | ok answer =>
      cases answer with
      | Err failed =>
          simp only [prepareChoiceH, StateT.run_map, support_map] at supported
          obtain ⟨actual, first, rfl⟩ := supported
          exact beacon_rejected_frame owner _ owners environment before actual first
      | Ok authenticated =>
          simp only [prepareChoiceH, StateT.run_pure, mem_support_pure_iff] at supported
          cases supported
          exact referenceFrame_refl before.2

/-- The active preparation prefix derives persistent frame preservation through its full authentication and abort choice. -/
theorem prepare_active_frame (publicIndex : Nat) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((prepareActiveH cfg.setup publicIndex owner oneTime pending aborted packet).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  simp only [prepareActiveH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  exact referenceFrame_trans _ _ _
    (prepare_prefix_frame cfg publicIndex pending aborted packet owners environment before actual first)
    (prepare_choice_frame owner oneTime actual.1.1.2 actual.1.2 actual.2 actual.1.1.1 result rest)

/-- Complete actual preparation preserves every persistent private reference field on all owner, phase and Rust outcomes. -/
theorem prepare_finish_frame (publicIndex : Nat) (packet : Option registration.ResponsePacket)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((prepareFinishH cfg.setup publicIndex packet).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  simp only [prepareFinishH, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[publicIndex]? with
  | none =>
      simp only [found, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact referenceFrame_refl before.2
  | some saved =>
      simp only [found] at supported
      cases phase : saved.phase with
      | fresh | freshWithCoins scalar | established completed | aborted control =>
          simp only [phase, StateT.run_pure, mem_support_pure_iff] at supported
          cases supported
          exact referenceFrame_refl before.2
      | initSent pending scalar =>
          simp only [phase] at supported
          cases terminal : pending.aborted_state with
          | fail failure | div =>
              simp only [terminal, StateT.run_pure, mem_support_pure_iff] at supported
              cases supported
              exact referenceFrame_refl before.2
          | ok aborted =>
              simp only [terminal] at supported
              exact prepare_active_frame cfg saved scalar owners environment before publicIndex pending aborted packet result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_choice_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_choice_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_active_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_active_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_choice_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_choice_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_active_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_active_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_finish_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.prepare_finish_frame

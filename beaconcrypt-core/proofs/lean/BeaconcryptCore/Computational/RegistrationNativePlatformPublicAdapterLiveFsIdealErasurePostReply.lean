-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureControlData

/-! The actual returned application is classified from the SAME reached physical owner address. Successful installation identifies that flag with its exact completed kernel, while refusal and absent replies are flag-independent. This removes the intermediate opening from the projected post output without a caller certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Read the initial-completion flag at the actual supplied physical address from this reached Word state. -/
def finishPhysicalErase (direction : Direction) (position owner : Nat) (before : State n source P KemSK) : Bool :=
  if initialSite direction position then physicalInitialLineage (n := n) before.1.1.server.world.world.owners owner else false

/-- The actual successful install supplies its own SAME completed-kernel flag despite its current counter mask. -/
theorem finish_physical_install (direction : Direction) (position owner : Nat)
    (shell : BeaconShell) (kernel : Kernel) (before : State n source P KemSK)
    (success : (installBeaconKernel owner shell kernel before.1.1.server.world.world).1 = true) :
    finishPhysicalErase direction position owner (installWordState owner shell kernel before) =
      completionErase direction position kernel := by
  change (if initialSite direction position then
    physicalInitialLineage (n := n) (installBeaconKernel owner shell kernel before.1.1.server.world.world).2.owners owner
    else false) = _
  rw [physical_lineage_install_at before.1.1.server.world.world owner shell kernel success]
  rfl

/-- Classify the actual returned application using its SAME reached physical table; all other projected fields are unchanged. -/
def projectFinishPhysical (direction : Direction) (position owner : Nat)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) :=
  projectFinishApplication direction position (finishPhysicalErase direction position owner result.2.2) result

/-- Every original after-opening branch supplies its own reached flag internally; no opening value is needed by the output map. -/
theorem after_opening_physical_map (direction : Direction) (position index : Nat)
    (saved : RegistrationNativeBeaconFrontend.Owner source) (opened : FinishOpened)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishPhysical direction position saved.worldOwner <$>
        ((((afterOpening index saved opened).run owners).run environment).run before) =
      projectFinishApplication direction position (openingErase direction position opened) <$>
        ((((afterOpening index saved opened).run owners).run environment).run before) := by
  cases opened with
  | fail error =>
    change projectFinishPhysical direction position saved.worldOwner <$>
      ((fun result => ((((.fail error : RustM (Option Pqxdh.Bytes)), owners), environment), (before.1, result.2))) <$>
        (World.maskedQueries (.inr (.advanceOwner saved.worldOwner .aborted))).run before.2) =
      projectFinishApplication direction position false <$>
        ((fun result => ((((.fail error : RustM (Option Pqxdh.Bytes)), owners), environment), (before.1, result.2))) <$>
          (World.maskedQueries (.inr (.advanceOwner saved.worldOwner .aborted))).run before.2)
    simp only [advance_word_exact, map_pure]
    rfl
  | div =>
    change projectFinishPhysical direction position saved.worldOwner <$>
      ((fun result => ((((.div : RustM (Option Pqxdh.Bytes)), owners), environment), (before.1, result.2))) <$>
        (World.maskedQueries (.inr (.advanceOwner saved.worldOwner .aborted))).run before.2) =
      projectFinishApplication direction position false <$>
        ((fun result => ((((.div : RustM (Option Pqxdh.Bytes)), owners), environment), (before.1, result.2))) <$>
          (World.maskedQueries (.inr (.advanceOwner saved.worldOwner .aborted))).run before.2)
    simp only [advance_word_exact, map_pure]
    rfl
  | ok outcome => cases outcome with
    | Err aborted =>
      change projectFinishPhysical direction position saved.worldOwner <$>
        ((fun result => ((((.ok none : RustM (Option Pqxdh.Bytes)), owners), environment), (before.1, result.2))) <$>
        (World.maskedQueries (.inr (.advanceOwner saved.worldOwner .aborted))).run before.2) =
        projectFinishApplication direction position false <$>
          ((fun result => ((((.ok none : RustM (Option Pqxdh.Bytes)), owners), environment), (before.1, result.2))) <$>
            (World.maskedQueries (.inr (.advanceOwner saved.worldOwner .aborted))).run before.2)
      simp only [advance_word_exact, map_pure]
      rfl
    | Ok completed =>
      simp only [afterOpening, install_continuation_run]
      split
      · rename_i success
        simp only [map_pure]
        exact congrArg (fun erase => (pure (projectFinishApplication direction position erase
          ((((.ok (some (TranscriptAuthParts.absSlice completed.application))), publishCompleted index completed owners), environment),
            (before.1, installWordState saved.worldOwner
              ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ completed.kernel before.2))) :
          OracleComp ServiceSpec _))
          (finish_physical_install direction position saved.worldOwner _ completed.kernel before.2 success)
      · rw [advance_word_exact]
        rfl

/-- The exact reached-address output projection equals the existing joint canonical after-opening data. Local address conditions stay for internal Finish discharge. -/
theorem after_opening_physical_view (direction : Direction) (position index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (opened : FinishOpened) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishPhysical direction position saved.worldOwner <$>
        ((((afterOpening index saved opened).run owners).run environment).run before) =
      pure (controlAfterOpeningData (source := source) direction position index saved.worldOwner
        (openingInstallView direction position opened) (projectedOwners direction position before.2.1.1 owners)
        environment (before.1, slotView direction position before.2)) := by
  rw [after_opening_physical_map, after_opening_view direction position index saved current owners found address]
  exact erased_after_opening_data direction position index saved.worldOwner _ _ _ _

/-- The reached-address joint output law lifts through the supplied actual handler without altering its state or adding an invariant. -/
theorem after_opening_physical_handler {S : Type} (handler : QueryImpl ServiceSpec (StateT S ProbComp))
    (replay : S) (direction : Direction) (position index : Nat)
    (saved current : RegistrationNativeBeaconFrontend.Owner source)
    (owners : RegistrationNativeBeaconFrontend.State source) (found : owners[index]? = some current)
    (address : current.worldOwner = saved.worldOwner) (opened : FinishOpened) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    Prod.map (projectFinishPhysical direction position saved.worldOwner) id <$>
      (simulateQ handler ((((afterOpening index saved opened).run owners).run environment).run before)).run replay =
      pure (controlAfterOpeningData (source := source) direction position index saved.worldOwner
        (openingInstallView direction position opened) (projectedOwners direction position before.2.1.1 owners)
        environment (before.1, slotView direction position before.2), replay) := by
  have map_eta {A B E F : Type} (left : A → E) (right : B → F) :
      Prod.map left right = (fun result => (left result.1, right result.2)) := by
    funext result
    cases result
    rfl
  have law := after_opening_physical_view direction position index saved current owners found address opened environment before
  have lifted := congrArg (fun work => (simulateQ handler work).run replay) law
  simpa only [simulateQ_map, simulateQ_pure, StateT.run_map, StateT.run_pure, map_eta, id_eq] using lifted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishPhysicalErase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishPhysicalErase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_physical_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_physical_install
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishPhysical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishPhysical
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_handler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_physical_install]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_handler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_opening_physical_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_opening_data]

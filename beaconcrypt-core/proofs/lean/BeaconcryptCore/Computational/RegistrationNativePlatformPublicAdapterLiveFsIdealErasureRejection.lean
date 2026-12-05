-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFinishLocals
/-! Actual Finish rejection charges and advances the same reached physical owner, then masks only current Native. Its original reply, detached locals, observations, saved snapshots and cache remain coupled to that one computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual advance keeps its administrative charge and applies the current-only mask to the same reached state. -/
def advanceWordState (index : Nat) (phase : InactivePhase) (before : State n source P KemSK) : State n source P KemSK :=
  maskCurrentSlotState (replaceRecord
    (advanceRecord index phase
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind .administrative before.1.1.server.world.world)).2 before)

/-- Exact full execution of the original charged and masked owner advance. -/
theorem advance_word_exact (index : Nat) (phase : InactivePhase) (before : State n source P KemSK) :
    (World.maskedQueries (.inr (.advanceOwner index phase))).run before =
      pure ((advanceRecord index phase
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind .administrative before.1.1.server.world.world)).1,
        advanceWordState index phase before) := by
  rw [World.maskedQueries, finish_native_run]
  unfold World.queries effects
  dsimp only [effectKind]
  rw [world_work_charge]
  have called : capability (.advanceOwner index phase)
      (chargeSlotKind .administrative before).1.1.server.world.world =
      pure (advanceRecord index phase (chargeSlotKind .administrative before).1.1.server.world.world) :=
    advance_capability_run index phase _
  simp only [worldWork, nativeWork, StateT.run, called, map_pure]
  rfl

/-- Every detached owner view is preserved by that real charge/advance/current-mask sequence. -/
theorem projected_owners_advance_word (direction : Direction) (position : Nat)
    (before : State n source P KemSK) (owners : RegistrationNativeBeaconFrontend.State source)
    (index : Nat) (phase : InactivePhase) :
    projectedOwners direction position (advanceWordState index phase before).1.1 owners =
      projectedOwners direction position before.1.1 owners := by
  change projectedOwners direction position (maskNative
    {(chargeSlotKind .administrative before).1.1 with server :=
      {(chargeSlotKind .administrative before).1.1.server with world :=
        {(chargeSlotKind .administrative before).1.1.server.world with world :=
          (advanceRecord index phase (chargeSlotKind .administrative before).1.1.server.world.world).2}}}) owners = _
  rw [projected_owners_mask, projected_owners_advance]
  exact projected_owners_charge direction position before.1.1 owners .administrative

/-- The canonical projected advance is the same full actual result, not a separately paired support witness. -/
theorem erased_advance_exact (direction : Direction) (position : Nat)
    (before : State n source P KemSK) (index : Nat) (phase : InactivePhase) :
    (erasedAdvanceWord (source := source) index phase).run (slotView direction position before) =
      pure ((advanceRecord index phase
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind .administrative before.1.1.server.world.world)).1,
        slotView direction position (advanceWordState index phase before)) := by
  have same := advance_word_view direction position before index phase
  rw [advance_word_exact, map_pure] at same
  exact same.symm

/-- Project the actual detached owner list against its own reached physical table and retain all other local coordinates. -/
def projectFinishLocals {A : Type} (direction : Direction) (position : Nat)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) :=
  (((result.1.1.1, projectedOwners direction position result.2.2.1.1 result.1.1.2), result.1.2),
    (result.2.1, slotView direction position result.2.2))

/-- Actual rejection preserves the original reply and detached locals while retaining the complete reached abort state. -/
theorem rejected_local_view {A : Type} (direction : Direction) (position : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
        ((((rejectedBase owner reply).run owners).run environment).run before) =
      (fun result => (((reply, projectedOwners direction position before.2.1.1 owners), environment),
        (before.1, result.2))) <$>
        (erasedAdvanceWord (source := source) owner.worldOwner .aborted).run (slotView direction position before.2) := by
  rw [erased_advance_exact]
  change projectFinishLocals direction position <$>
    ((fun result => (((reply, owners), environment), (before.1, result.2))) <$>
      (World.maskedQueries (.inr (.advanceOwner owner.worldOwner .aborted))).run before.2) = _
  rw [advance_word_exact]
  simp only [map_pure, projectFinishLocals, projected_owners_advance_word]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advanceWordState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advanceWordState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_word_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_word_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_advance_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_advance_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_advance_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_advance_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishLocals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectFinishLocals

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejected_local_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejected_local_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_word_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_capability_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_work_charge]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rejected_local_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_advance_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projected_owners_advance_word]

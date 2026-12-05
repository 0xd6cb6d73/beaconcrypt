-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish

/-!
The full masked projection of the initial ideal experiment.

Every query of the initial game is an ordinary command other than Finish, a challenge, a read, or a Finish command. For each of them the earlier steps give the three premises of the identical-until-bad argument on the projection `piI` with the bad predicate `badT` (stop flag or escape receipt): a bad projection stays bad; two states with the same unflagged projection give the same masked projected one-query law; and at an unflagged state both values of the hidden bit give the same masked projected one-query law. The lane-I masked projection theorem turns these per-query facts into the statement for a whole adversary program: from any starting state, the masked projected outcome of the flattened initial handler has the same distribution for both bits. The statement is exact, with no loss and no further assumption.
-/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject (piI badT flat_absorb flat_step_ordinary flat_step_read)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge (flat_step_challenge)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord (ordinaryNonFinish)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr (flat_congr_nonfinish)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish (flat_congr_finish)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatStateI initialFlat)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut masked_projection)

/-- Every query of the initial game is an ordinary command other than Finish, a challenge, a read, or a Finish command. -/
theorem flat_cover {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (q : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain) :
    (∃ query, ordinaryNonFinish query ∧ q = .inl (.inl query)) ∨
      (∃ session left right, q = .inl (.inr (.build session left right))) ∨
      (∃ request, q = .inr request) ∨
      (∃ owner raw, q = .inl (.inl (.inr (.finish owner raw)))) := by
  rcases q with (query | ⟨session, left, right⟩) | request
  · rcases query with coin | ⟨_, _, _⟩ | _ | _ | ⟨_, _⟩ | ⟨owner, raw⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩
    all_goals first
      | exact .inr (.inr (.inr ⟨owner, raw, rfl⟩))
      | exact .inl ⟨_, by exact True.intro, rfl⟩
  · exact .inr (.inl ⟨session, left, right, rfl⟩)
  · exact .inr (.inr (.inl ⟨request, rfl⟩))

section Word
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World)

/-- Congruence premise of the masked projection for every query. -/
theorem flat_congr (b : Bool)
    (q : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (s s' : FlatStateI n source P KemSK) (same : piI s = piI s') (good : ¬ badT (piI s)) :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b q).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world b q).run s' := by
  rcases flat_cover q with ⟨query, notFinish, rfl⟩ | ⟨session, left, right, rfl⟩ | ⟨request, rfl⟩ | ⟨owner, raw, rfl⟩
  · exact flat_congr_nonfinish cfg rootIndex target world b (.inl (.inl query)) notFinish s s' same good
  · exact flat_congr_nonfinish cfg rootIndex target world b (.inl (.inr (.build session left right))) trivial s s' same good
  · exact flat_congr_nonfinish cfg rootIndex target world b (.inr request) trivial s s' same good
  · exact flat_congr_finish cfg rootIndex target world b owner raw s s' same good

/-- Step premise of the masked projection for every query: at an unflagged state both bits give the same masked projected law. -/
theorem flat_step
    (q : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (s : FlatStateI n source P KemSK) (good : ¬ badT (piI s)) :
    maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world false q).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (initialFlat cfg rootIndex target world true q).run s := by
  rcases q with (query | ⟨session, left, right⟩) | request
  · exact flat_step_ordinary cfg rootIndex target world query s good
  · exact flat_step_challenge cfg rootIndex target world session left right s good
  · exact flat_step_read cfg rootIndex target world request s good

/-- The full masked projection of the initial ideal: for every adversary program and every starting state, the masked projected outcome of the flattened initial handler has the same distribution for both bits. -/
theorem initial_masked {α : Type}
    (prog : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) α)
    (s : FlatStateI n source P KemSK) :
    maskOut badT <$> Prod.map id piI <$> (simulateQ (initialFlat cfg rootIndex target world false) prog).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$> (simulateQ (initialFlat cfg rootIndex target world true) prog).run s :=
  masked_projection (initialFlat cfg rootIndex target world) piI badT (flat_absorb cfg rootIndex target world)
    (flat_congr cfg rootIndex target world) (flat_step cfg rootIndex target world) prog s

end Word

/-- Re-export: the projection of the flattened initial state. -/
abbrev piI := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.piI

/-- Re-export: the bad predicate on the projection (stop flag or escape receipt). -/
abbrev badT := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.badT

/-- Re-export: the bad predicate of the flattened state factors through the projection. -/
abbrev bad_factors := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.bad_factors

/-- Re-export: the Finish congruence premise. -/
abbrev flat_congr_finish := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.flat_congr_finish

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_cover
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.initial_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.initial_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.piI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.piI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.badT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.badT
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.bad_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.bad_factors
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_congr_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps.flat_congr_finish
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr

/-!
The export surface of the initial ideal step premises for every query other than Finish.

The projection `piI` of the flattened initial state keeps the client's stop core, selected challenge, public transcript and source ordinal verbatim, replaces each private application entry by its length, applies the erasure step's layer-(a) projection at the initial payload view to the Word, cell, Known and random CTX states (with the seal counters as its stamp), and keeps the escape receipt. The bad predicate `badT` (stop flag or escape receipt) is a predicate of this projection and is absorbing.

Ordinary queries and reads never read the hidden bit. An admitted challenge is one public view query followed by one Build of the selected payload; the erasure step's initial Build law makes the masked projected laws of both payloads agree, because every result it masks (a known-key seal during the challenge) raises the escape receipt. Unflagged read results come from Word replies that are neither `stopped` nor `policy`.

For every query other than Finish, two states with the same projection give the same masked projected one-query law: the client reads every Word reply only through public data that the erasure step's reply view keeps.
-/
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild

/-- The projection of the flattened initial state. -/
abbrev piI := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.piI

/-- The bad predicate on the projection: stop flag or escape receipt. -/
abbrev badT := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.badT

/-- The bad predicate of the flattened state factors through the projection. -/
abbrev bad_factors := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.bad_factors

/-- Absorption premise. -/
abbrev flat_absorb := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_absorb

/-- Ordinary step premise. -/
abbrev flat_step_ordinary := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_step_ordinary

/-- Read step premise. -/
abbrev flat_step_read := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject.flat_step_read

/-- Challenge step premise. -/
abbrev flat_step_challenge := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.flat_step_challenge

/-- Withheld material demands raise the stop flag. -/
abbrev slot_demand_flag := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge.slot_demand_flag

/-- Queries other than Finish. -/
abbrev nonFinish := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.nonFinish

/-- Congruence premise for every query other than Finish. -/
abbrev flat_congr_nonfinish := @RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr.flat_congr_nonfinish

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.piI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.piI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.badT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.badT
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.bad_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.bad_factors
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_absorb
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_step_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_step_ordinary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_step_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_step_read
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_step_challenge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_step_challenge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.slot_demand_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.slot_demand_flag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.nonFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.nonFinish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_congr_nonfinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild.flat_congr_nonfinish

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsBuild

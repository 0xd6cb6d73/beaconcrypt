-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedCallbackSpan
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles

/-! The literal source tape selects callback openings by their actual source ordinal. Each opening retains its complete physical prestate, including its private KEM pool; internal stages and closings cannot create another opening or replace an earlier one. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}

/-- One actual source query together with the exact physical store retained before that query. -/
structure Opening (n : Nat) (KemSK R P : Type) where
  query : Spec.Domain
  stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P

/-- Only a literal callback opening contributes an opening receipt. -/
def eventOpening : Event n KemSK R P → Option (Opening n KemSK R P)
  | .opened query stored => some ⟨query, stored⟩
  | _ => none

/-- All actual source openings, in their original order, retaining each complete source prestate. -/
def openings (log : Log n KemSK R P) : List (Opening n KemSK R P) := log.filterMap eventOpening

/-- Deterministic selection of the callback at a pre-opening source ordinal. -/
def openingAt (ordinal : Nat) (log : Log n KemSK R P) : Option (Opening n KemSK R P) :=
  (openings log)[ordinal]?

/-- Concatenating source tapes concatenates their actual opening receipts. -/
theorem openings_append (first second : Log n KemSK R P) :
    openings (first ++ second) = openings first ++ openings second := List.filterMap_append

/-- Internal source stages contribute no additional opening receipt. -/
theorem openings_stages (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage) :
    openings (stages.map (Event.stage (n := n) (KemSK := KemSK) (R := R) (P := P))) = [] := by
  induction stages with
  | nil => rfl
  | cons stage rest ih => exact ih

private theorem shadow_close_position (query : Spec.Domain)
    (reply : RustM (Spec.Range query × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R))
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close query reply before).position = before.position := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.close
  repeat' first | rfl | split

/-- The private lineage clock counts exactly literal source openings, independently of stages and API reads. -/
theorem scan_position (log : Log n KemSK R P)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan log before).position =
      before.position + (openings log).length := by
  induction log generalizing before with
  | nil => exact (Nat.add_zero _).symm
  | cons event rest ih =>
    change (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan rest
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.step event before)).position = _
    rw [ih]
    cases event with
    | opened query stored =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.step, openings,
        List.filterMap_cons, eventOpening, List.length_cons]
      omega
    | stage selected =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.step,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.stage]
      split <;> rfl
    | closed query reply backend =>
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.step, shadow_close_position]
      rfl

/-- The actual cold-source ordinal is the index of the next physical opening receipt. -/
theorem clock_length (log : Log n KemSK R P) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan log).position = (openings log).length := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty, Nat.zero_add] using
    scan_position log RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty

/-- The next opening selects precisely its actual prestate, for every later suffix. -/
theorem openingAt_next (past future : Log n KemSK R P) (query : Spec.Domain)
    (stored : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P) :
    openingAt (openings past).length (past ++ Event.opened query stored :: future) = some ⟨query, stored⟩ := by
  simp [openingAt, openings, eventOpening]

/-- One source ordinal cannot select two different query/prestate receipts, including under aliased keys. -/
theorem openingAt_unique (ordinal : Nat) (log : Log n KemSK R P) (first second : Opening n KemSK R P)
    (left : openingAt ordinal log = some first) (right : openingAt ordinal log = some second) : first = second :=
  Option.some.inj (left.symm.trans right)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.eventOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.eventOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openings

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openings_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openings_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openings_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openings_stages

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.scan_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.scan_position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.clock_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt_unique

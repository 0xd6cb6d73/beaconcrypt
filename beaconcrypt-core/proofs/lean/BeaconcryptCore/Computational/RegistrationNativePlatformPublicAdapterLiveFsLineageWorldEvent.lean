-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceProbe
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton
/-! Public position selectors partition the complete keyed event. The root, both lineage exclusions and target-key exclusion remain common factors in every part. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld
open PqxdhJointKdfGame PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService

/-- Adding a world-free public selector retains the entire original keyed event as a common factor. -/
theorem keyed_selector {X : Type} (source : FixedHkdfSha512NoSaltSource) (world : World)
    (ok selector : X → Bool) (span : Direction → X → Nat) (cands : X → List RootOutput)
    (position : X → Option (Direction × Nat)) (point : X) :
    eventK source world (fun x => ok x && selector x) span cands position point =
      (eventK source world ok span cands position point && selector point) := by
  simp only [eventK, event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event]
  ac_rfl

/-- A true complete keyed event implies the original public gate. -/
theorem keyed_ok {X : Type} (source : FixedHkdfSha512NoSaltSource) (world : World)
    (ok : X → Bool) (span : Direction → X → Nat) (cands : X → List RootOutput)
    (position : X → Option (Direction × Nat)) (point : X)
    (accepted : eventK source world ok span cands position point = true) : ok point = true := by
  exact (Bool.and_eq_true_iff.mp (eventK_event source world ok span cands position point accepted)).1

/-- A finite selected position contributes exactly one indicator whenever the common event is true. -/
theorem position_indicator (D : Nat) (accepted : Bool) (position : Option (Direction × Nat))
    (covered : accepted = true → ∃ direction depth, depth < D ∧ position = some (direction, depth)) :
    (if accepted then 1 else 0 : ENNReal) =
      ∑ choice : Direction × Fin D,
        if accepted && decide (position = some (choice.1, choice.2.val)) then 1 else 0 := by
  classical
  cases h : accepted with
  | false => simp
  | true =>
    obtain ⟨direction, depth, bound, rfl⟩ := covered h
    have identify (choice : Direction × Fin D) :
        (some (direction, depth) = some (choice.1, choice.2.val)) ↔
          choice = (direction, (⟨depth, bound⟩ : Fin D)) := by
      rcases choice with ⟨other, index⟩
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      exact and_congr eq_comm eq_comm
    simp [identify]

/-- Above-threshold acceptance has exactly one finite interval position; all other indicators vanish. -/
theorem interval_indicator (D lower : Nat) (direction : Direction) (accepted : Bool)
    (position : Option (Direction × Nat))
    (covered : accepted = true → ∃ selected depth, depth < D ∧ position = some (selected, depth)) :
    (if accepted && position.any (fun q => decide (q.1 = direction ∧ lower ≤ q.2)) then 1 else 0 : ENNReal) =
      ∑ choice : ↥(Finset.Ico lower D),
        if accepted && decide (position = some (direction, choice.val)) then 1 else 0 := by
  classical
  cases h : accepted with
  | false => simp
  | true =>
    obtain ⟨selected, depth, bound, rfl⟩ := covered h
    by_cases same : selected = direction
    · subst selected
      by_cases above : lower ≤ depth
      · have member : depth ∈ Finset.Ico lower D := Finset.mem_Ico.mpr ⟨above, bound⟩
        have identify (choice : ↥(Finset.Ico lower D)) :
            (some (direction, depth) = some (direction, choice.val)) ↔ choice = ⟨depth, member⟩ := by
          simp only [Option.some.injEq, Prod.mk.injEq, true_and, Subtype.ext_iff]
          exact eq_comm
        simp [above, identify]
      · have different (choice : ↥(Finset.Ico lower D)) : depth ≠ choice.val := by
          intro equal
          exact above (equal ▸ (Finset.mem_Ico.mp choice.property).1)
        simp [above, different]
    · simp [same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.keyed_selector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.keyed_selector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.keyed_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.keyed_ok

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.position_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.position_indicator

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.interval_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.interval_indicator

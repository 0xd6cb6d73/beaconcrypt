-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopFirstCell
/-! The first-cell event isolates only the hidden chain zero. Every root, other-direction chain, later chain and unchanged client decision remains in the target-free observer. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Replacing the stopped start preserves every chain except the selected chain zero. -/
theorem chain_withStart (source : FixedHkdfSha512NoSaltSource) (world : World)
    (direction : Direction) (value : RootOutput) (first : FullOutput) (rest : List FullOutput)
    (present : world.cells direction = first :: rest) (other : Direction) (index : Nat)
    (outside : other ≠ direction ∨ index ≠ 0) :
    chainAt source ((withStart world direction value).start other)
        ((withStart world direction value).cells other) index =
      chainAt source (world.start other) (world.cells other) index := by
  by_cases same : other = direction
  · subst other
    have nonzero : index ≠ 0 := outside.resolve_left (not_not.mpr rfl)
    cases index with
    | zero => exact False.elim (nonzero rfl)
    | succ index =>
      simpa only [withStart, Function.update_self, present] using
        chain_after_first source value (world.start direction) first rest index
  · simp only [withStart, Function.update_of_ne same]

variable {Result : Type}

/-- Every original root or lineage exclusion except the selected chain-zero exclusion. -/
def RemainingBad (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput)
    (point : Result × World) : Prop :=
  point.2.root ∈ cands point.1 ∨ ∃ other index,
    index < span other point.1 ∧ (other ≠ direction ∨ index ≠ 0) ∧
      chainAt source (point.2.start other) (point.2.cells other) index ∈ cands point.1

open Classical in
/-- The target-free observer retains the unchanged client decision and all remaining exclusions. -/
noncomputable def restOk (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput)
    (point : Result × World) : Bool :=
  ok point.1 && !decide (RemainingBad source direction span cands point)

/-- The hidden start is checked against the original candidates precisely when its span contains zero. -/
def hiddenCands (direction : Direction) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (point : Result × World) : List RootOutput :=
  if 0 < span direction point.1 then cands point.1 else []

/-- The hidden-coordinate candidate test is the original span-and-membership condition. -/
theorem mem_hiddenCands (direction : Direction) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (point : Result × World) (value : RootOutput) :
    value ∈ hiddenCands direction span cands point ↔
      0 < span direction point.1 ∧ value ∈ cands point.1 := by
  by_cases positive : 0 < span direction point.1 <;> simp [hiddenCands, positive]

/-- The complete old byte-exclusion failure splits into the remaining failure and only hidden zero. -/
theorem bad_first_start (source : FixedHkdfSha512NoSaltSource) (world : World)
    (direction : Direction) (value : RootOutput) (first : FullOutput) (rest : List FullOutput)
    (present : world.cells direction = first :: rest) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (result : Result) :
    (world.root ∈ cands result ∨ ∃ other index, index < span other result ∧
      chainAt source (world.start other) (world.cells other) index ∈ cands result) ↔
      RemainingBad source direction span cands (result, withStart world direction value) ∨
        world.start direction ∈ hiddenCands direction span cands (result, withStart world direction value) := by
  constructor
  · rintro (seen | ⟨other, index, depth, seen⟩)
    · exact Or.inl (Or.inl seen)
    · by_cases same : other = direction ∧ index = 0
      · obtain ⟨same, zero⟩ := same
        subst other
        subst index
        exact Or.inr ((mem_hiddenCands direction span cands _ _).2
          ⟨depth, by simpa only [chainAt] using seen⟩)
      · have outside : other ≠ direction ∨ index ≠ 0 := not_and_or.mp same
        exact Or.inl (Or.inr ⟨other, index, depth, outside, by
          rw [chain_withStart source world direction value first rest present other index outside]
          exact seen⟩)
  · rintro (remaining | hidden)
    · rcases remaining with seen | ⟨other, index, depth, outside, seen⟩
      · exact Or.inl seen
      · exact Or.inr ⟨other, index, depth, by
          rw [chain_withStart source world direction value first rest present other index outside] at seen
          exact seen⟩
    · obtain ⟨depth, seen⟩ := (mem_hiddenCands direction span cands _ _).1 hidden
      exact Or.inr ⟨direction, 0, depth, by simpa only [chainAt] using seen⟩

/-- The original World event is exactly the generic private-coordinate decision, with no gate dropped. -/
theorem event_first_start (source : FixedHkdfSha512NoSaltSource) (world : World)
    (direction : Direction) (value : RootOutput) (first : FullOutput) (rest : List FullOutput)
    (present : world.cells direction = first :: rest) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event source world ok span cands result =
      RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateDecision
        (restOk source direction ok span cands) (hiddenCands direction span cands)
        (world.start direction) (result, withStart world direction value) := by
  apply Bool.eq_iff_iff.mpr
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.privateDecision, restOk,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [bad_first_start source world direction value first rest present span cands result,
    not_or, and_assoc]

/-- Isolating hidden zero adds no candidate to the original list. -/
theorem hiddenCands_length (direction : Direction) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (point : Result × World) :
    (hiddenCands direction span cands point).length ≤ (cands point.1).length := by
  unfold hiddenCands
  split <;> simp

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop









/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_withStart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_withStart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.RemainingBad' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.RemainingBad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.restOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.restOk

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.hiddenCands' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.hiddenCands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.mem_hiddenCands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.mem_hiddenCands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.bad_first_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.bad_first_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.event_first_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.event_first_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.hiddenCands_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.hiddenCands_length

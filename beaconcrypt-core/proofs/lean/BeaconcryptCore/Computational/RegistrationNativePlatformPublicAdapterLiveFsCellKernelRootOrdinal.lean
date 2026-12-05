-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhCorrelatedExpand
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! A private reduction can guess the first source family-query occurrence without choosing by root bytes or assuming one root per KEM session. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal
open PqxdhCorrelatedExtractFamily (Message)

/-- The chronological first occurrence of the exact family coordinate. -/
def ordinal (selected : Message) (labels : List Message) : Nat :=
  labels.findIdx (fun label => decide (label = selected))

/-- An actually present coordinate has a valid ordinal in the complete callback list. -/
theorem in_range (selected : Message) (labels : List Message) (present : selected ∈ labels) :
    ordinal selected labels < labels.length := by
  exact List.findIdx_lt_length_of_exists ⟨selected, present, by simp⟩

/-- The ordinal points to the original coordinate, not an equal-valued root. -/
theorem at_ordinal (selected : Message) (labels : List Message) (present : selected ∈ labels) :
    labels[ordinal selected labels]'(in_range selected labels present) = selected := by
  have found := List.findIdx_getElem (xs := labels) (p := fun label => decide (label = selected))
    (w := in_range selected labels present)
  exact of_decide_eq_true found

/-- No earlier family request has the selected coordinate, even when later roots happen to have equal bytes. -/
theorem before_ordinal (selected : Message) (labels : List Message) (index : Nat)
    (earlier : index < ordinal selected labels) :
    labels[index]'(Nat.lt_of_lt_of_le earlier (List.findIdx_le_length)) ≠ selected := by
  have missing := List.not_of_lt_findIdx (p := fun label => decide (label = selected)) earlier
  simpa only [decide_eq_false_iff_not] using missing

/-- Once a coordinate has appeared, later callbacks cannot change its first ordinal. -/
theorem append_stable (selected : Message) (past future : List Message) (present : selected ∈ past) :
    ordinal selected (past ++ future) = ordinal selected past := by
  unfold ordinal
  rw [List.findIdx_append]
  simp [present]

/-- A previously absent coordinate first appears exactly at the old history length. -/
theorem fresh_index (selected : Message) (past : List Message) (absent : selected ∉ past) :
    ordinal selected (past ++ [selected]) = past.length := by
  unfold ordinal
  have noEarlier : past.findIdx (fun current => decide (current = selected)) = past.length := by
    apply List.findIdx_eq_length_of_false
    intro current present
    simp only [decide_eq_false_iff_not]
    intro same
    exact absent (same ▸ present)
  rw [List.findIdx_append, noEarlier]
  simp

/-- The original callback budget gives the exact finite range for a private index partition. -/
theorem bounded (selected : Message) (labels : List Message) (present : selected ∈ labels)
    (cap : Nat) (lengthBound : labels.length ≤ cap) : ordinal selected labels < cap :=
  Nat.lt_of_lt_of_le (in_range selected labels present) lengthBound

#guard_full_output_values bounded includes [in_range]
#guard_full_output_values append_stable includes [List.findIdx_append]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.ordinal' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.in_range' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.in_range

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.at_ordinal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.at_ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.before_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.before_ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.append_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.append_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.bounded' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.fresh_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.fresh_index

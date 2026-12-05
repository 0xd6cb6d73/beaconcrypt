-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily
/-! Private source Word receipts determine first root-family coordinates without testing secret root outputs. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily (Admitted message)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal (ordinal)
variable {T KemSK : Type}

/-- Only an admitted opaque KEM-word request invokes the correlated root family. -/
def coordinate (entry : WordRead T KemSK) : Option PqxdhCorrelatedExtractFamily.Message :=
  match entry.word with
  | .literal _ => none
  | .atom => if Admitted entry.original then some (message entry.original) else none

def labels (trace : List (WordRead T KemSK)) : List PqxdhCorrelatedExtractFamily.Message :=
  trace.filterMap coordinate

/-- A recorded admitted opaque source request contributes its exact four-coordinate family label. -/
theorem included (trace : List (WordRead T KemSK)) (entry : WordRead T KemSK)
    (recorded : entry ∈ trace) (atom : entry.word = .atom) (admitted : Admitted entry.original) :
    message entry.original ∈ labels trace := by
  apply List.mem_filterMap.mpr
  exact ⟨entry, recorded, by simp [coordinate, atom, admitted]⟩

/-- Filtering literal or refused requests cannot increase the number of actual root callbacks. -/
theorem labels_bound (trace : List (WordRead T KemSK)) : (labels trace).length ≤ trace.length :=
  List.length_filterMap_le coordinate trace

/-- Its first-coordinate ordinal is in range, with no assumption that this KEM session has only one root. -/
theorem ordinal_bound (trace : List (WordRead T KemSK)) (entry : WordRead T KemSK)
    (recorded : entry ∈ trace) (atom : entry.word = .atom) (admitted : Admitted entry.original)
    (cap : Nat) (bounded : (labels trace).length ≤ cap) :
    ordinal (message entry.original) (labels trace) < cap :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.bounded _ _
    (included trace entry recorded atom admitted) cap bounded

/-- That index is the first occurrence of the actual symbolic coordinate, and later callbacks cannot change it. -/
theorem ordinal_first (trace : List (WordRead T KemSK)) (entry : WordRead T KemSK)
    (recorded : entry ∈ trace) (atom : entry.word = .atom) (admitted : Admitted entry.original) :
    (labels trace)[ordinal (message entry.original) (labels trace)]'
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.in_range _ _ (included trace entry recorded atom admitted)) = message entry.original :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.at_ordinal _ _ (included trace entry recorded atom admitted)

#guard_full_output_values labels_bound includes [coordinate]
#guard_full_output_values ordinal_bound includes [included, RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.bounded]
#guard_full_output_values ordinal_first includes [included, RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.at_ordinal]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.coordinate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.included' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.included

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.ordinal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.ordinal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.ordinal_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.ordinal_first

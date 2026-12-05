-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerUsed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelLiveOccurrence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal
/-! The first source-coordinate occurrence of a recorded producer is private and independent of root bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
variable {T KemSK : Type}

/-- The exact producer binding has a first matching request/word occurrence in the actual history. -/
theorem first (history : List (WordRead T KemSK))
    (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (entries : List Entry) (entry : Entry) (present : entry ∈ entries)
    (positions : entries.map Entry.binding = receipts.retained)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) receipts)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered history receipts) :
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original ∧
    ∃ index, ∃ bound : index < history.length,
      (history[index]).original = entry.binding.root.original ∧
      (history[index]).word = entry.binding.root.word ∧
      ∀ earlier, ∀ earlierBound : earlier < history.length, earlier < index →
        (history[earlier]).original ≠ entry.binding.root.original ∨
        (history[earlier]).word ≠ entry.binding.root.word := by
  classical
  have recorded : entry.binding ∈ receipts.retained := by
    rw [← positions, List.mem_map]
    exact ⟨entry, present, rfl⟩
  have admitted := descriptors.2 entry.binding recorded
  have captured := covered.2 entry.binding recorded admitted.2
  obtain ⟨index, bound, original, word⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_index history entry.binding.root captured
  have existsIndex : ∃ index, ∃ bound : index < history.length,
      (history[index]).original = entry.binding.root.original ∧ (history[index]).word = entry.binding.root.word :=
    ⟨index, bound, original, word⟩
  let first := Nat.find existsIndex
  obtain ⟨firstBound, firstOriginal, firstWord⟩ := Nat.find_spec existsIndex
  refine ⟨admitted, first, firstBound, firstOriginal, firstWord, ?_⟩
  intro earlier earlierBound earlierFirst
  by_contra noDifference
  push Not at noDifference
  exact (Nat.find_min existsIndex earlierFirst) ⟨earlierBound, noDifference.1, noDifference.2⟩

/-- The first occurrence and, for an atom, its family ordinal are within the actual history cap. -/
theorem first_bounded (history : List (WordRead T KemSK))
    (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (entries : List Entry) (entry : Entry) (present : entry ∈ entries)
    (positions : entries.map Entry.binding = receipts.retained)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) receipts)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered history receipts)
    (cap : Nat) (historyBound : history.length ≤ cap) :
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original ∧
    ∃ index, ∃ bound : index < history.length,
      (history[index]).original = entry.binding.root.original ∧
      (history[index]).word = entry.binding.root.word ∧ index < cap ∧
      (entry.binding.root.word = .atom → RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.ordinal
        (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.binding.root.original)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels history) < cap) ∧
      ∀ earlier, ∀ earlierBound : earlier < history.length, earlier < index →
        (history[earlier]).original ≠ entry.binding.root.original ∨
        (history[earlier]).word ≠ entry.binding.root.word := by
  obtain ⟨admitted, index, bound, original, word, earliest⟩ := first history receipts entries entry present positions descriptors covered
  refine ⟨admitted, index, bound, original, word, Nat.lt_of_lt_of_le bound historyBound, ?_, earliest⟩
  intro atom
  have labelsBound := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.labels_bound history).trans historyBound
  have entryAtom : (history[index]).word = .atom := word.trans atom
  have entryAdmitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (history[index]).original := by
    simpa only [original] using admitted
  have ordinal := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.ordinal_bound history
    (history[index]) (List.getElem_mem bound) entryAtom entryAdmitted cap labelsBound
  simpa only [original] using ordinal

#guard_full_output_values first_bounded includes [first, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal.ordinal_bound]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first_bounded

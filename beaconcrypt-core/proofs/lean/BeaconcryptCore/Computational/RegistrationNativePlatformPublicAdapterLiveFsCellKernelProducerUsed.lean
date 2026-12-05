-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues
/-! Every stored producer reference has an actual admitted root callback in the source history and is protected by the memo's existing used-reference invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerUsed
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair (entryReference reference)
variable {T KemSK : Type}

/-- Every exact producer entry references an actually used memo root, derived from the callback and source-admission histories. -/
theorem entry_used (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (trace : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
    (history : List (WordRead T KemSK)) (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (entries : List Entry) (entry : Entry) (present : entry ∈ entries)
    (positions : entries.map Entry.binding = receipts.retained)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) receipts)
    (covered : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered history receipts)
    (paired : history.map entryReference = trace)
    (used : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used memo trace) :
    entry.binding.root.key ∈ memo.used := by
  have recorded : entry.binding ∈ receipts.retained := by
    rw [← positions, List.mem_map]
    exact ⟨entry, present, rfl⟩
  have admitted := descriptors.2 entry.binding recorded
  have fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed entry.binding.root.original := admitted.2
  obtain ⟨root, rootPresent, originalEq, wordEq⟩ := covered.2 entry.binding recorded fixed
  have tracePresent : some entry.binding.root.key ∈ trace := by
    rw [← paired, List.mem_map]
    refine ⟨root, rootPresent, ?_⟩
    simp [entryReference, reference, originalEq, wordEq, admitted,
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root.key]
  exact used _ tracePresent

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerUsed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerUsed.entry_used' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerUsed.entry_used

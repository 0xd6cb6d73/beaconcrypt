-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory
open RegistrationNativePlatformPublicAdapterTargetCoordinates (returns parses parsedOrdinal)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser (parsedCount)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)

/-- The public transcript counts the same parsed attempts, bounds all allocated handles, and identifies each exact private producer receipt. -/
structure History (wire : RegistrationNativeWire.Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (entries : List Entry) (parsed allocated : Nat) : Prop where
  counted : parsed = parsedCount wire transcript
  handles : ∀ entry ∈ transcript, ∀ handle, returns handle entry = true → handle < allocated
  receipts : ∀ entry ∈ entries, ∃ raw,
    PqxdhDeploymentTranscript.acceptOf transcript entry.binding.handle = some raw ∧
    RegistrationNativeWire.readInit wire raw = some entry.binding.context.packet ∧
    parsedOrdinal wire transcript entry.binding.handle = some entry.ordinal

private theorem receipt_keep (wire : RegistrationNativeWire.Wire) (transcript suffix : List PqxdhDeploymentInterface.Entry)
    (entry : Entry) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.acceptOf transcript entry.binding.handle = some raw)
    (ordinal : parsedOrdinal wire transcript entry.binding.handle = some entry.ordinal) :
    PqxdhDeploymentTranscript.acceptOf (transcript ++ suffix) entry.binding.handle = some raw ∧
      parsedOrdinal wire (transcript ++ suffix) entry.binding.handle = some entry.ordinal := by
  constructor
  · unfold PqxdhDeploymentTranscript.acceptOf at found ⊢
    simp only [List.findSome?_append, found, Option.or]
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.ordinal_keep wire _ transcript suffix 0 _ ordinal

/-- A refused or malformed Accept still advances the exact public parsed count, without allocating a session or adding a producer. -/
theorem accept_none (wire : RegistrationNativeWire.Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (entries : List Entry) (parsed allocated : Nat) (raw : Pqxdh.Bytes)
    (prior : History wire transcript entries parsed allocated) :
    History wire (transcript ++ [⟨.inl (.inr (.accept raw)), none⟩]) entries
      (parsed + (RegistrationNativeWire.readInit wire raw).isSome.toNat) allocated := by
  refine ⟨?_, ?_, ?_⟩
  · simp [parsedCount, List.countP_append, parses, prior.counted, Bool.toNat]
    rfl
  · simpa [List.mem_append, or_imp, forall_and, returns] using prior.handles
  · exact fun entry present =>
      let ⟨bytes, found, decoded, ordinal⟩ := prior.receipts entry present
      let kept := receipt_keep wire transcript _ entry bytes found ordinal
      ⟨bytes, kept.1, decoded, kept.2⟩
/-- An actual fresh successful Accept appends its own packet and the preceding parser count as a permanent public receipt. -/
theorem accept_some (wire : RegistrationNativeWire.Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (entries : List Entry) (parsed allocated : Nat) (raw : Pqxdh.Bytes)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (sameHandle : binding.handle = allocated)
    (decoded : RegistrationNativeWire.readInit wire raw = some binding.context.packet)
    (prior : History wire transcript entries parsed allocated) :
    History wire (transcript ++ [⟨.inl (.inr (.accept raw)), some allocated⟩])
      (entries ++ [⟨binding, parsed⟩])
      (parsed + (RegistrationNativeWire.readInit wire raw).isSome.toNat) (allocated + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [parsedCount, List.countP_append, parses, prior.counted, Bool.toNat]
    rfl
  · refine List.forall_mem_append.mpr ⟨fun entry present handle returned => Nat.lt_trans (prior.handles entry present handle returned) (Nat.lt_succ_self allocated), ?_⟩
    simp [returns]
  · have fresh : ∀ entry ∈ transcript, returns allocated entry = false := fun entry present =>
      Bool.eq_false_iff.mpr (fun returned => Nat.lt_irrefl allocated (prior.handles entry present allocated returned))
    refine List.forall_mem_append.mpr ⟨fun entry present =>
      let ⟨bytes, found, decoded, ordinal⟩ := prior.receipts entry present
      let kept := receipt_keep wire transcript _ entry bytes found ordinal
      ⟨bytes, kept.1, decoded, kept.2⟩, ?_⟩
    have receipt := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.fresh_receipt wire allocated transcript [] raw fresh
    exact List.forall_mem_singleton.mpr ⟨raw, by simpa only [List.append_nil, sameHandle] using receipt.1, decoded,
      by simpa only [List.append_nil, sameHandle, prior.counted] using receipt.2⟩

/-- A non-Accept public ledger entry preserves every prior producer receipt and the exact parser prefix. -/
theorem nonaccept (wire : RegistrationNativeWire.Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (entries : List Entry) (parsed allocated : Nat) (next : PqxdhDeploymentInterface.Entry)
    (notParsed : parses wire next = false) (noHandle : ∀ handle, returns handle next = false)
    (prior : History wire transcript entries parsed allocated) :
    History wire (transcript ++ [next]) entries parsed allocated := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [parsedCount, List.countP_append, notParsed] using prior.counted
  · exact List.forall_mem_append.mpr ⟨prior.handles, List.forall_mem_singleton.mpr (fun handle returned =>
      False.elim (Bool.noConfusion ((noHandle handle).symm.trans returned)))⟩
  · exact fun entry present =>
      let ⟨bytes, found, decoded, ordinal⟩ := prior.receipts entry present
      let kept := receipt_keep wire transcript _ entry bytes found ordinal
      ⟨bytes, kept.1, decoded, kept.2⟩

/-- Cold public history has no parsed attempts, allocated sessions or producer stamps. -/
theorem empty (wire : RegistrationNativeWire.Wire) : History wire [] [] 0 0 :=
  ⟨rfl, by simp, by simp⟩

#guard_full_output_values accept_some includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.fresh_receipt]
#guard_full_output_values accept_none includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.ordinal_keep]
#guard_full_output_values nonaccept includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser.ordinal_keep]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.accept_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.nonaccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.empty

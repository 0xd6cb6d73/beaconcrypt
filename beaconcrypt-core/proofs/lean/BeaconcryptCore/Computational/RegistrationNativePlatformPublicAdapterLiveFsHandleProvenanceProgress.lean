-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceOrigin
/-! Concrete controller steps preserve pinned chronology and append exactly matching permanent root receipts and per-call handle observations. Structural composition retains refusal positions and callback order. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- One concrete observed step has the same ordered receipt and observation suffix. -/
structure ReceiptProgress (index : Nat) (before after : List (Option Handle) × StateH n source P KemSK) : Prop where
  chronology : CacheChronology index before.2 → CacheChronology index after.2
  appended : ∃ suffix, after.2.1.2.2 = before.2.1.2.2 ++ suffix ∧
    after.1 = before.1 ++ suffix.map WordReadH.reply

theorem receiptProgress_refl (index : Nat) (before : List (Option Handle) × StateH n source P KemSK) :
    ReceiptProgress index before before := ⟨id, [], by simp⟩

theorem receiptProgress_trans (index : Nat) (before middle after : List (Option Handle) × StateH n source P KemSK)
    (first : ReceiptProgress index before middle) (second : ReceiptProgress index middle after) :
    ReceiptProgress index before after := by
  rcases first.appended with ⟨earlier, firstReads, firstObs⟩
  rcases second.appended with ⟨suffix, secondReads, secondObs⟩
  exact ⟨second.chronology ∘ first.chronology, earlier ++ suffix,
    by rw [secondReads, firstReads, List.append_assoc],
    by rw [secondObs, firstObs, List.map_append, List.append_assoc]⟩

/-- Pure transport needs only the actual cache, receipt and local observation fields. -/
theorem receiptProgress_fields (index : Nat) (before after : List (Option Handle) × StateH n source P KemSK)
    (cache : after.2.2 = before.2.2) (reads : after.2.1.2.2 = before.2.1.2.2) (observed : after.1 = before.1) :
    ReceiptProgress index before after :=
  ⟨fun prior => by simpa only [CacheChronology, cache, reads] using prior,
    [], by simpa only [List.append_nil] using reads,
    by simpa only [List.map_nil, List.append_nil] using observed⟩

theorem receiptProgress_frame (index : Nat) (before after : List (Option Handle) × StateH n source P KemSK)
    (actual : ReferenceFrame before.2 after.2) (observed : after.1 = before.1) :
    ReceiptProgress index before after := receiptProgress_fields index before after actual.cache actual.reads observed

/-- Actual root-presence callbacks append the same one receipt and handle observation. -/
theorem program_progress (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index selected).run before)) :
    ReceiptProgress index before result.2 := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨leaf, actual, rfl⟩ := supported
  exact ⟨fun prior => leaf_chronology hmac index _ selected.2 before.2 leaf prior actual,
    [⟨(before.2.1.1, before.2.1.2.1),
      RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1, selected.2, leaf.1⟩],
    leaf_append hmac index _ selected.2 before.2 leaf (request_fixed selected.1) actual,
    by simp only [request_fixed, ite_true, List.map_cons, List.map_nil]⟩

theorem root_program_progress {Value : Type} (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ (rootProgramH hmac index) work).run before)) :
    ReceiptProgress index before result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ receiptProgress_refl index before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact receiptProgress_trans index before actual.2 result.2
        (program_progress hmac index query before actual first) (ih actual.1 actual.2 result rest)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ReceiptProgress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ReceiptProgress
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_refl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receiptProgress_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.program_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.program_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.root_program_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.root_program_progress

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceLeafReceipt
/-! Successful original source resumption retains exactly its own pre-clear root reference. The root program therefore identifies the final recorded occurrence without a byte comparison. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem resume_server_reference (pending : agreement.RootKdfPending) (word : Word) (present : Bool)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word present = .server ready) :
    ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key pending word ∧ present = true := by
  cases present <;> cases candidate : pending.candidate <;>
    simp_all [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume]
  all_goals exact congrArg (fun value : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server => value.reference) completed.symm

theorem leaf_append (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK)
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    result.2.1.2.2 = before.1.2.2 ++
      [(⟨(before.1.1, before.1.2.1), request, word, result.1⟩ : WordReadH n source P KemSK)] := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨actual, _actual, rfl⟩ := supported
    simp [leafResult, fixed]
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    subst result
    simp [leafResult, fixed]


theorem completion_server_receipt (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : result ∈ support ((simulateQ (rootProgramH hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before))
    (completed : result.1 = .server ready) :
    ∃ handle : Handle,
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending) ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key pending word ∧
      result.2.2.1.2.2 = before.2.1.2.2 ++
        [(⟨(before.2.1.1, before.2.1.2.1),
          RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending,
          word, some handle⟩ : WordReadH n source P KemSK)] ∧
      result.2.1 = before.1 ++ [some handle] ∧
      result.2.2.1.1.roots ready.reference = handle := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map,
    simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨presence, actual, rfl⟩ := supported
  have resumed := resume_server_reference pending word presence.1 ready completed
  simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at actual
  obtain ⟨leaf, leafSupport, rfl⟩ := actual
  cases reply : leaf.1 with
  | none => simp only [reply, Option.isSome_none, Bool.false_eq_true, and_false] at resumed
  | some handle =>
    have facts := leaf_some hmac index _ word before.2 leaf handle leafSupport reply
    refine ⟨handle, facts.1, resumed.1, ?_, ?_, ?_⟩
    · simpa only [reply] using leaf_append hmac index _ word before.2 leaf (request_fixed pending) leafSupport
    · simp only [request_fixed, ite_true]
    · simpa only [resumed.1, RegistrationNativePlatformPublicAdapterArchivalRootReference.key] using facts.2.2


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.resume_server_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.resume_server_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.completion_server_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.completion_server_receipt

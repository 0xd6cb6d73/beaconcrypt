-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsLeafInv
/-! The actual root leaf preserves current and saved root-reference coherence, root constructor discipline, and successful receipt admission. Saved receipts use their own frozen native maps. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- A successful actual root leaf returns an admitted coherent handle and installs that exact handle at its requested key. -/
theorem leaf_some (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK) (handle : Handle)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before))
    (reply : result.1 = some handle) :
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request ∧
      KnownH hmac result.2.2.1 (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle ∧
      result.2.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) = handle := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨sampled, sampledSupport, rfl⟩ := supported
    have same : sampled.1 = handle := Option.some.inj reply
    exact ⟨admitted, same ▸ root_known hmac index _ before.2 sampled sampledSupport,
      by simpa only [leafResult, Function.update_self] using same⟩
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    simp only [supported, leafResult, reduceCtorEq] at reply

/-- The actual root-presence program preserves the full invariant of its reached private state. -/
theorem program_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (prior : InvW hmac before.2)
    (supported : result ∈ support ((rootProgramH hmac index selected).run before)) : InvW hmac result.2.2 := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨leaf, leafSupport, rfl⟩ := supported
  exact leaf_inv hmac index _ selected.2 before.2 leaf prior leafSupport

/-- A true actual root-presence reply supplies coherence at the exact installed reference without a completion premise. -/
theorem program_known (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index selected).run before)) (success : result.1 = true) :
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) ∧
      KnownH hmac result.2.2.2.1
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key selected.1 selected.2)
        (result.2.2.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalRootReference.key selected.1 selected.2)) := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨leaf, leafSupport, rfl⟩ := supported
  cases reply : leaf.1 with
  | none => simp only [reply, Option.isSome_none, Bool.false_eq_true] at success
  | some handle =>
      have actual := leaf_some hmac index _ selected.2 before.2 leaf handle leafSupport reply
      exact ⟨actual.1, actual.2.2.symm ▸ actual.2.1⟩

/-- Successful completion constructors refer to the reached private map; rejection carries no capability. -/
noncomputable def CompletionKnown (hmac : PqxdhSecretInputKdf.HmacSha512) (cache : RootOracleH.QueryCache)
    (native : NativeH n source P) : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion → Prop
  | .rejected _ => True
  | .server ready => KnownH hmac cache ready.reference (native.roots ready.reference)
  | .beacon ready => KnownH hmac cache ready.reference (native.roots ready.reference)

/-- The actual source resumption uses precisely the pre-clear reference established by its presence reply. -/
theorem resume_known (hmac : PqxdhSecretInputKdf.HmacSha512) (cache : RootOracleH.QueryCache)
    (native : NativeH n source P) (pending : agreement.RootKdfPending) (word : Word) (present : Bool)
    (known : present = true → KnownH hmac cache
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key pending word)
      (native.roots (RegistrationNativePlatformPublicAdapterArchivalRootReference.key pending word))) :
    CompletionKnown hmac cache native (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word present) := by
  cases present with
  | false =>
      cases candidate : pending.candidate <;> simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
        Bool.false_eq_true, ite_false, candidate, CompletionKnown]
  | true =>
      cases candidate : pending.candidate <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
        ite_true, candidate, CompletionKnown] using known rfl

/-- The actual root-reference program derives both its invariant and completion coherence from its source leaf. -/
theorem completion_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW hmac before.2)
    (supported : result ∈ support ((simulateQ (rootProgramH hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before)) :
    InvW hmac result.2.2 ∧ CompletionKnown hmac result.2.2.2.1 result.2.2.1.1 result.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map,
    simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨present, actual, rfl⟩ := supported
  exact ⟨program_inv hmac index (pending, word) before present prior actual,
    resume_known hmac present.2.2.2.1 present.2.2.1.1 pending word present.1
      (fun success => (program_known hmac index (pending, word) before present actual success).2)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.program_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.program_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.program_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.CompletionKnown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.CompletionKnown
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.resume_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.resume_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.completion_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.completion_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.completion_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_some, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.program_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.program_known, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.resume_known]

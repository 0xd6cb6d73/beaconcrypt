-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordCore
/-! The actual root leaf appends its original request, symbolic word, optional reply and pre-call snapshot at the fixed-info boundary. Its final receipt is identified by occurrence, without interpreting any root bytes. -/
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

theorem request_fixed (pending : agreement.RootKdfPending) :
    RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed,
    RegistrationNativePlatformPublicAdapterArchivalRootReference.request, PqxdhRefinement.absBytes_PQXDH_INFO]

theorem leaf_last (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK)
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    result.2.1.2.2.getLast? =
      some (⟨(before.1.1, before.1.2.1), request, word, result.1⟩ : WordReadH n source P KemSK) := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨actual, _actual, rfl⟩ := supported
    simp [leafResult, fixed]
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    subst result
    simp [leafResult, fixed]


theorem program_last (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index selected).run before)) :
    ∃ reply : Option Handle, result.1 = reply.isSome ∧
      result.2.2.1.2.2.getLast? = some (⟨(before.2.1.1, before.2.1.2.1),
        RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1,
        selected.2, reply⟩ : WordReadH n source P KemSK) ∧
      result.2.1 = before.1 ++ [reply] := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨leaf, leafSupport, rfl⟩ := supported
  exact ⟨leaf.1, rfl, leaf_last hmac index _ selected.2 before.2 leaf (request_fixed selected.1) leafSupport,
    by simp only [request_fixed, ite_true]⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.request_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.request_fixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_last

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.program_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.program_last

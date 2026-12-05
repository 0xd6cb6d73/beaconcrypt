-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace
/-! Adaptive actual reference-driver callbacks produce a private chronological suffix whose source replies are exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (Valid)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace (Used raw)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace (Store handler)
variable {S Value : Type}

/-- A supported driver query appends observations and never changes the value of any previously used key. -/
theorem query_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (query : Spec.Domain) (before : Store (S := S)) (result : Spec.Range query × Store (S := S))
    (valid : Valid hmac before.1.1) (supported : result ∈ support ((handler hmac other query).run before)) :
    before.1.2 <+: result.2.1.2 ∧ ∀ key, key ∈ before.1.1.used → key ∈ result.2.1.1.used ∧ result.2.1.1.roots key = before.1.1.roots key := by
  cases query with
  | inl selected =>
    simp only [handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run, support_map, Set.mem_image] at called
    obtain ⟨rootResult, rootCalled, same⟩ := called
    cases same
    have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) selected.2 before.1.1 rootResult valid rootCalled
    constructor
    · split <;> simp
    · exact kept.2
  | inr query =>
    simp only [handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact ⟨List.prefix_refl _, fun _ used => ⟨used, rfl⟩⟩

/-- Arbitrary adaptive driver execution preserves the previous reference trace and every old memo value. -/
theorem program_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec Value) (before : Store (S := S)) (result : Value × Store (S := S))
    (valid : Valid hmac before.1.1) (used : Used before.1.1 before.1.2)
    (supported : result ∈ support ((simulateQ (handler hmac other) work).run before)) :
    Valid hmac result.2.1.1 ∧ Used result.2.1.1 result.2.1.2 ∧ before.1.2 <+: result.2.1.2 ∧
      ∀ key, key ∈ before.1.1.used → key ∈ result.2.1.1.used ∧ result.2.1.1.roots key = before.1.1.roots key := by
  refine OracleComp.simulateQ_run_preserves_inv_of_query (handler hmac other)
    (fun current => Valid hmac current.1.1 ∧ Used current.1.1 current.1.2 ∧ before.1.2 <+: current.1.2 ∧
      ∀ key, key ∈ before.1.1.used → key ∈ current.1.1.used ∧ current.1.1.roots key = before.1.1.roots key)
    ?_ work before ⟨valid, used, List.prefix_refl _, fun _ old => ⟨old, rfl⟩⟩ result supported
  intro query current prior reached called
  have inv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.query_invariant hmac other query current reached prior.1 prior.2.1 called
  have kept := query_keeps hmac other query current reached prior.1 called
  refine ⟨inv.1, inv.2, prior.2.2.1.trans kept.1, ?_⟩
  intro key old
  have earlier := prior.2.2.2 key old
  have later := kept.2 key earlier.1
  exact ⟨later.1, later.2.trans earlier.2⟩

/-- The newly appended private references all occur in the reached memo and reconstruct exactly the source observation suffix. -/
theorem program_suffix (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec Value) (before : Store (S := S)) (result : Value × Store (S := S))
    (valid : Valid hmac before.1.1) (used : Used before.1.1 before.1.2)
    (supported : result ∈ support ((simulateQ (handler hmac other) work).run before)) :
    ∃ suffix, result.2.1.2 = before.1.2 ++ suffix ∧ Used result.2.1.1 suffix ∧
      raw result.2.1.1 result.2.1.2 = raw before.1.1 before.1.2 ++ raw result.2.1.1 suffix := by
  have kept := program_keeps hmac other work before result valid used supported
  obtain ⟨suffix, same⟩ := kept.2.2.1
  refine ⟨suffix, same.symm, ?_, ?_⟩
  · intro key present
    apply kept.2.1 key
    rw [← same]
    exact List.mem_append_right _ present
  · rw [← same]
    unfold raw RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.toObs
    rw [List.map_append]
    have old := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw_stable before.1.1 result.2.1.1 before.1.2 used
      (fun key present => (kept.2.2.2 key present).2)
    exact congrArg (fun values => values ++ _) old

#guard_full_output_values program_suffix includes [program_keeps, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw_stable]
#guard_full_output_values program_keeps includes [query_keeps, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.query_invariant]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.query_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.query_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.program_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.program_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.program_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.program_suffix

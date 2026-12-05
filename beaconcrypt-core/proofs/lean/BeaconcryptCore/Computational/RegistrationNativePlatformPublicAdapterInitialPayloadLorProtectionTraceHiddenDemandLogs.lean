-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
/-! The exact native SDK demand classifier records selected messages even when the material service refuses or a later source operation fails. This structural trace fact retains every real query and reply. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemandLogs
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (Traces traces_pure traces_query_bind traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace (nativeDemand)
open RegistrationNativeRelatedFamily (Message)
variable {n : Nat} {A S : Type}
private theorem trace_selected (predicate : Message → Prop)
    (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) A)
    (safe : work.AllQueriesSatisfy (fun query => match query with | .inl message => predicate message | .inr _ => True)) :
    ∀ result ∈ Traces nativeDemand work, ∀ message ∈ result.2, predicate message := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    intro result reached message member
    rw [traces_pure] at reached
    cases reached
    simp at member
  | query_bind query next ih =>
    intro result reached message member
    rw [traces_query_bind] at reached
    obtain ⟨reply, rest, restTrace, rfl⟩ := reached
    rw [allQueriesSatisfy_query_bind_iff] at safe
    cases query with
    | inl demand =>
      simp only [nativeDemand, Option.toList_some, List.singleton_append, List.mem_cons] at member
      rcases member with rfl | later
      · exact safe.1
      · exact ih reply (safe.2 reply) rest restTrace message later
    | inr effect =>
      simp only [nativeDemand, Option.toList_none, List.nil_append] at member
      exact ih reply (safe.2 reply) rest restTrace message member
/-- Every reached native demand log under a concrete stateful interpretation preserves its source query predicate. -/
theorem selected (predicate : Message → Prop)
    (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) A)
    (safe : work.AllQueriesSatisfy (fun query => match query with | .inl message => predicate message | .inr _ => True))
    (implementation : QueryImpl (RegistrationNativePlatformServerFrontendCompiler.Spec n) (StateT S ProbComp))
    (before : S) (output : (A × List Message) × S)
    (supported : output ∈ support ((simulateQ implementation
      ((simulateQ (traceImpl nativeDemand) work).run [])).run before))
    (message : Message) (member : message ∈ output.1.2) : predicate message := by
  have traced : output.1 ∈ Traces nativeDemand work := by
    apply OracleComp.support_simulateQ_run'_subset implementation
      ((simulateQ (traceImpl nativeDemand) work).run []) before
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst supported
  exact trace_selected predicate work safe output.1 traced message member
#guard_full_output_values selected includes [trace_selected, OracleComp.support_simulateQ_run'_subset]
#guard_full_output_values selected excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemandLogs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemandLogs.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemandLogs.selected

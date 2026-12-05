-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
/-! Protected-query certificates reach the actual private root collector without a reconstructed input or root inverse. Only roots appended by the current source computation are constrained; arbitrary older private root history is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace
variable {n : Nat} {KemSK E S A : Type} {mlSource : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec
  (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S

def Allowed (target : Option PqxdhJointIdentity.DhOutput) :
    (Spec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl request) => RegistrationNativeRelatedFamily.Protected target (absBytes request.input)
  | _ => True

def Related (target : Option PqxdhJointIdentity.DhOutput) (before after : Trace (S := S)) : Prop :=
  ∀ root ∈ after.roots, root ∈ before.roots ∨ RegistrationNativeRelatedFamily.Protected target (absBytes root.request.input)

private theorem related_refl (target : Option PqxdhJointIdentity.DhOutput) (before : Trace (S := S)) : Related target before before :=
  fun _ member => Or.inl member
private theorem related_trans (target : Option PqxdhJointIdentity.DhOutput) (before middle after : Trace (S := S))
    (first : Related target before middle) (later : Related target middle after) : Related target before after := by
  intro root member
  rcases later root member with old | guarded
  · exact first root old
  · exact Or.inr guarded

/-- A literal allowed root call appends its actual private request and optional reply; every other callback retains exactly the previous root list. -/
theorem query (implementation : QueryImpl (Spec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (target : Option PqxdhJointIdentity.DhOutput) (selected : (Spec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).Domain)
    (allowed : Allowed (KemSK := KemSK) target selected) (before : S × Trace (S := S))
    (result : (Spec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).Range selected × (S × Trace (S := S)))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation selected).run before)) :
    Related target before.2 result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler, StateT.run, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  intro root member
  rcases selected with old | (request | publicQuery)
  · exact Or.inl member
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.record, List.mem_append, List.mem_singleton] at member
    rcases member with previous | rfl
    · exact Or.inl previous
    · exact Or.inr allowed
  · exact Or.inl member

/-- The whole supported source computation preserves all older roots and derives protection for every newly recorded root request, including absent replies. -/
theorem program (implementation : QueryImpl (Spec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (target : Option PqxdhJointIdentity.DhOutput)
    (work : OracleComp (Spec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)) A)
    (allowed : work.AllQueriesSatisfy (Allowed (KemSK := KemSK) target)) (before : S × Trace (S := S))
    (result : A × (S × Trace (S := S)))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) work).run before)) :
    Related target before.2 result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact related_refl target before.2
  | query_bind selected next ih =>
    have parts := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact related_trans target before.2 middle.2.2 result.2.2
      (query implementation target selected parts.1 before middle called)
      (ih middle.1 (parts.2 middle.1) middle.2 continued)

private theorem old_allowed (target : Option PqxdhJointIdentity.DhOutput)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old
      (n := n) (source := mlSource) (E := E) (KemSK := KemSK)) A) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed work).AllQueriesSatisfy (Allowed (KemSK := KemSK) target) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | query_bind selected next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, ih⟩

private theorem core_allowed (checks : PqxdhServerAuthExperiment.Checks)
    (target : Option PqxdhJointIdentity.DhOutput) (selected : RegistrationAgreementExecutor.Spec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot.Allowed target selected) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore
      (n := n) (source := mlSource) (E := E) (KemSK := KemSK) checks selected).AllQueriesSatisfy (Allowed (KemSK := KemSK) target) := by
  cases selected with
  | root request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore, allQueriesSatisfy_query_iff]
    exact allowed
  | _ => exact old_allowed target _

/-- Actual source request logging and primitive compilation preserve the root request's exact protected bytes and issue no additional root call. -/
theorem agreement_program (checks : PqxdhServerAuthExperiment.Checks)
    (target : Option PqxdhJointIdentity.DhOutput) (work : OracleComp RegistrationAgreementExecutor.Spec A)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot.Allowed target)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement
      (n := n) (source := mlSource) (E := E) (KemSK := KemSK) checks) work).AllQueriesSatisfy (Allowed (KemSK := KemSK) target) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | query_bind selected next ih =>
    have parts := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
    simp only [simulateQ_bind, simulateQ_spec_query]
    apply allQueriesSatisfy_bind
    · unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement
      exact allQueriesSatisfy_bind (old_allowed target _) (fun _ => core_allowed checks target selected parts.1)
    · exact fun reply => ih reply (parts.2 reply)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.agreement_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionTrace.agreement_program

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerProgram
/-! A producer stamp, once recorded, stays at the same chronological position through later typed calls. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry)
variable {I S Value : Type} {spec : OracleSpec I}

/-- A monitored callback only appends private producer records. -/
theorem query_suffix (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) (query : spec.Domain)
    (before : S × List Entry) (result : spec.Range query × (S × List Entry))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation counter receipts service query).run before)) :
    ∃ suffix, result.2.2 = before.2 ++ suffix := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  subst result
  exact ⟨_, rfl⟩

/-- Arbitrary later adaptive calls preserve the whole initial producer-record prefix. -/
theorem program_suffix (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) (work : OracleComp spec Value)
    (before : S × List Entry) (result : Value × (S × List Entry))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation counter receipts service) work).run before)) :
    ∃ suffix, result.2.2 = before.2 ++ suffix := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation counter receipts service)
    (fun current => ∃ suffix, current.2 = before.2 ++ suffix) ?_ work before ⟨[], by simp⟩ result called
  intro query current old reached call
  obtain ⟨earlier, prior⟩ := old
  obtain ⟨later, post⟩ := query_suffix counter receipts service query current reached call
  refine ⟨earlier ++ later, ?_⟩
  rw [post, prior, List.append_assoc]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory.query_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory.query_suffix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory.program_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerHistory.program_suffix

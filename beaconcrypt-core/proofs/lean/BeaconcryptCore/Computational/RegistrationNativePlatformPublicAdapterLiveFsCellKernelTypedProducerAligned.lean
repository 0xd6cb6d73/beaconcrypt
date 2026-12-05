-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix
/-! The private producer sidecar stays position-aligned with the ordered source receipts; no equality of root or packet bytes selects an occurrence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry additions)
variable {I S Value : Type} {spec : OracleSpec I}

def Aligned (receipts : S → State) (current : S × List Entry) : Prop :=
  current.2.map Entry.binding = (receipts current.1).retained

/-- Appending the exact new suffix preserves the receipt's original positions. -/
theorem append_aligned (counter : Nat) (before after : State) (entries : List Entry)
    (aligned : entries.map Entry.binding = before.retained)
    (suffix : List RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (appended : after.retained = before.retained ++ suffix) :
    (entries ++ additions counter before after).map Entry.binding = after.retained := by
  simp [additions, List.map_append, aligned, appended, Function.comp_def]

/-- The monitor preserves alignment whenever the actual callback keeps the old receipt prefix. -/
theorem query_aligned (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) (query : spec.Domain)
    (before : S × List Entry) (result : spec.Range query × (S × List Entry))
    (aligned : Aligned receipts before)
    (prefixLaw : ∀ after ∈ support ((service query).run before.1),
      ∃ suffix, (receipts after.2).retained = (receipts before.1).retained ++ suffix)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation counter receipts service query).run before)) :
    Aligned receipts result.2 := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  subst result
  obtain ⟨suffix, appended⟩ := prefixLaw actual reached
  exact append_aligned (counter before.1) (receipts before.1) (receipts actual.2) before.2 aligned suffix appended

/-- Alignment is preserved over the actual adaptive driver when each of its source callbacks is append-only. -/
theorem program_aligned (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) (work : OracleComp spec Value)
    (before : S × List Entry) (result : Value × (S × List Entry))
    (aligned : Aligned receipts before)
    (prefixLaw : ∀ query state after, after ∈ support ((service query).run state) →
      ∃ suffix, (receipts after.2).retained = (receipts state).retained ++ suffix)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation counter receipts service) work).run before)) :
    Aligned receipts result.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation counter receipts service)
    (Aligned receipts) ?_ work before aligned result called
  intro query current old reached call
  exact query_aligned counter receipts service query current reached old (fun after supported => prefixLaw query current.1 after supported) call

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.append_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.append_aligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.query_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.query_aligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.program_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.program_aligned

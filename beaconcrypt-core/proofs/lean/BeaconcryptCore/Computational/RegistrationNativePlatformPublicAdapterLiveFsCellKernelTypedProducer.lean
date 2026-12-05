-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor
/-! A private typed-call observer stamps newly retained Bindings with the actual source counter before that same call. It does not add a query or alter any reply or source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Binding State)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (Entry additions additions_single)
variable {I S Value : Type} {spec : OracleSpec I}

def implementation (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) : QueryImpl spec (StateT (S × List Entry) ProbComp) :=
  fun query before => (fun result => (result.1, (result.2, before.2 ++ additions (counter before.1) (receipts before.1) (receipts result.2)))) <$> (service query).run before.1

/-- The complete result and source state are unchanged for every query. -/
theorem query_erase (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) (query : spec.Domain) (before : S × List Entry) :
    Prod.map id Prod.fst <$> (implementation counter receipts service query).run before = (service query).run before.1 := by
  simp only [implementation, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']

/-- The observer erases over any adaptive typed-callback program. -/
theorem program_erase (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) (work : OracleComp spec Value) (before : S × List Entry) :
    Prod.map id Prod.fst <$> (simulateQ (implementation counter receipts service) work).run before =
      (simulateQ service work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_erase counter receipts service) work before

/-- If this exact call appended one Binding, the monitor records it with its own pre-call counter. -/
theorem query_single (counter : S → Nat) (receipts : S → State)
    (service : QueryImpl spec (StateT S ProbComp)) (query : spec.Domain) (before : S × List Entry)
    (result : spec.Range query × (S × List Entry)) (binding : Binding)
    (called : result ∈ support ((implementation counter receipts service query).run before))
    (appended : (receipts result.2.1).retained = (receipts before.1).retained ++ [binding]) :
    (result.1, result.2.1) ∈ support ((service query).run before.1) ∧
      result.2.2 = before.2 ++ [⟨binding, counter before.1⟩] := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  subst result
  exact ⟨reached, by simp [additions_single _ _ _ _ appended]⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.program_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_single

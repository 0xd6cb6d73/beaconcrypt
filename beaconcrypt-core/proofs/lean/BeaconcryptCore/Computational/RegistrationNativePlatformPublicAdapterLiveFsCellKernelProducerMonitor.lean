-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained
/-! Private producer monitoring pairs each actual newly appended retention receipt with the source counter at that very callback. It forwards the underlying service unchanged; connecting this counter to an Accept ordinal requires the concrete source counter law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Binding State)
open RegistrationNativePlatformPublicAdapterArchivalWordRetained (Spec)
variable {n : Nat} {E KemSK S Value : Type} {source : RegistrationNativeMldsa.Source}

/-- One private producer record retains the complete actual Binding, not a byte-keyed lookup. -/
structure Entry where
  binding : Binding
  ordinal : Nat

def additions (ordinal : Nat) (before after : State) : List Entry :=
  (after.retained.drop before.retained.length).map (fun binding => ⟨binding, ordinal⟩)

/-- Observe exactly one source call and its appended receipts; the counter is read privately before that call. -/
def implementation (counter : S → Nat)
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × State) ProbComp)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT ((S × State) × List Entry) ProbComp) :=
  fun query before => (fun result => (result.1, (result.2, before.2 ++ additions (counter before.1.1 - 1) before.1.2 result.2.2))) <$> (service query).run before.1

/-- A monitored query has the same result and complete underlying state as the original query. -/
theorem query_erase (counter : S → Nat)
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × State) ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : (S × State) × List Entry) :
    Prod.map id Prod.fst <$> (implementation counter service query).run before = (service query).run before.1 := by
  simp only [implementation, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']

/-- Erasure holds for the complete adaptive program, including failure replies. -/
theorem program_erase (counter : S → Nat)
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × State) ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : (S × State) × List Entry) :
    Prod.map id Prod.fst <$> (simulateQ (implementation counter service) work).run before =
      (simulateQ service work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_erase counter service) work before

/-- A single literal receipt append records that exact Binding with the private callback counter. -/
theorem additions_single (ordinal : Nat) (before after : State) (binding : Binding)
    (appended : after.retained = before.retained ++ [binding]) :
    additions ordinal before after = [⟨binding, ordinal⟩] := by
  simp [additions, appended]


/-- A reached single append records the actual callback's Binding and pre-call counter together. -/
theorem query_single (counter : S → Nat)
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × State) ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : (S × State) × List Entry)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × ((S × State) × List Entry))
    (binding : Binding) (supported : result ∈ support ((implementation counter service query).run before))
    (appended : result.2.1.2.retained = before.1.2.retained ++ [binding]) :
    (result.1, result.2.1) ∈ support ((service query).run before.1) ∧
      result.2.2 = before.2 ++ [⟨binding, counter before.1.1 - 1⟩] := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ supported
  subst result
  exact ⟨reached, by simp [additions_single _ _ _ _ appended]⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.implementation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.implementation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.query_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.program_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions_single
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.query_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.query_single

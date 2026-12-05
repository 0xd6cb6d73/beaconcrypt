-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix
/-! Callbacks that do not perform retention cannot add a producer receipt. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding Spec step)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet (Quiet)
variable {n : Nat} {KemSK E S : Type} {source : RegistrationNativeMldsa.Source}

/-- Every non-retain source callback leaves the ordered receipt list intact. -/
theorem step_same (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query) (before : State)
    (quiet : Quiet (KemSK := KemSK) query) : (step query reply before).retained = before.retained := by
  rcases query with (native | current) | ((primitive | root) | post)
  all_goals try rfl
  cases current with
  | retain accepted => exact False.elim quiet
  | authenticate pin packet => exact False.elim quiet
  | _ => rfl

/-- An adaptive program whose actual queries are quiet adds no receipts. -/
theorem program_same {Value : Type}
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S × State) (result : Value × (S × State))
    (quiet : work.AllQueriesSatisfy (Quiet (KemSK := KemSK)))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before)) :
    result.2.2.retained = before.2.retained := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨reply, middle⟩, first, rest⟩ := called
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before (reply, middle) first
    exact (ih reply middle result (quiet.2 reply) rest).trans (by rw [actual.2]; exact step_same query reply before.2 quiet.1)

#guard_full_output_values program_same includes [step_same, RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.step_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.step_same
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.program_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.program_same

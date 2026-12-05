-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual receipt instrumentation never removes a previously recorded source Binding. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding Spec step)
variable {n : Nat} {KemSK E S : Type} {source : RegistrationNativeMldsa.Source}

/-- Every literal callback keeps every older Binding, irrespective of replies. -/
theorem step_keeps (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (before : State) (binding : Binding) (present : binding ∈ before.retained) :
    binding ∈ (step query reply before).retained := by
  rcases query with (native | current) | ((primitive | root) | post)
  all_goals try exact present
  cases current with
  | retain accepted =>
    cases reply with
    | fail error | div => exact present
    | ok handle => cases handle with
      | none => exact present
      | some handle => cases context : before.context with
        | none => simp [step, context]; exact present
        | some context => cases pending : before.pending with
          | none => simp [step, context, pending]; exact present
          | some pending => simp [step, context, pending, present]
  | authenticate pin packet =>
    cases reply with
    | fail error | div => exact present
    | ok value =>
      rcases value with ⟨events, outcome⟩
      cases outcome <;> exact present
  | _ => exact present

/-- Any adaptive receipt-instrumented execution preserves membership of every earlier Binding. -/
theorem program_keeps {Value : Type}
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S × State) (binding : Binding) (present : binding ∈ before.2.retained)
    (result : Value × (S × State))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before)) :
    binding ∈ result.2.2.retained := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
    (fun current => binding ∈ current.2.retained) ?_ work before present result called
  intro query current old reached call
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query current reached call
  rw [actual.2]
  exact step_keeps query reached.1 current.2 binding old

#guard_full_output_values program_keeps includes [step_keeps, RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.step_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.step_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory.program_keeps

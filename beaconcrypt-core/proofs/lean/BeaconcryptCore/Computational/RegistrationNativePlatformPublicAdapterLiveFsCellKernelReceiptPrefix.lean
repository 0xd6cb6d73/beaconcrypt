-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReceiptHistory
/-! Retention records are append-only in the actual receipt interpreter, including all failure branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding Spec step)
variable {n : Nat} {KemSK E S : Type} {source : RegistrationNativeMldsa.Source}

/-- Each source callback appends zero or one receipt and never reorders prior receipts. -/
theorem step_suffix (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query) (before : State) :
    ∃ suffix, (step query reply before).retained = before.retained ++ suffix := by
  rcases query with (native | current) | ((primitive | root) | post)
  all_goals try (solve | refine ⟨[], ?_⟩; simp [step])
  cases current with
  | retain accepted =>
    cases reply with
    | fail error | div => exact ⟨[], by simp [step]⟩
    | ok handle => cases handle with
      | none => exact ⟨[], by simp [step]⟩
      | some handle => cases context : before.context with
        | none => exact ⟨[], by simp [step, context]⟩
        | some ctx => cases pending : before.pending with
          | none => exact ⟨[], by simp [step, context, pending]⟩
          | some rootValue => exact ⟨[⟨ctx, rootValue, accepted, handle⟩], by simp [step, context, pending]⟩
  | authenticate pin packet =>
    cases reply with
    | fail error | div => exact ⟨[], by simp [step]⟩
    | ok value => rcases value with ⟨events, outcome⟩; cases outcome <;> exact ⟨[], by simp [step]⟩
  | _ => exact ⟨[], by simp [step]⟩

/-- The complete adaptive source execution keeps the original ordered receipt prefix. -/
theorem program_suffix {Value : Type}
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S × State) (result : Value × (S × State))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before)) :
    ∃ suffix, result.2.2.retained = before.2.retained ++ suffix := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
    (fun current => ∃ suffix, current.2.retained = before.2.retained ++ suffix) ?_ work before ⟨[], by simp⟩ result called
  intro query current old reached call
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query current reached call
  obtain ⟨suffix, prior⟩ := old
  obtain ⟨added, step⟩ := step_suffix query reached.1 current.2
  refine ⟨suffix ++ added, ?_⟩
  rw [actual.2, step, prior, List.append_assoc]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.step_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.step_suffix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix

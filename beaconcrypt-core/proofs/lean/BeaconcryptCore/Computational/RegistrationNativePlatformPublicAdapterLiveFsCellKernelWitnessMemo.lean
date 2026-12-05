-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots
/-! Actual uniform-root callbacks record a symbolic reference and retain its exact reply across later lookups. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo
open RegistrationNativeSecretWord (Key)
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State Valid step)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (RootValue)

/-- Every supported actual memo lookup records its returned root under that exact symbolic key. -/
theorem step_record (hmac : HmacSha512) (key : Key) (before : State) (result : RootValue × State)
    (supported : result ∈ support ((step hmac key).run before)) :
    key ∈ result.2.used ∧ result.2.roots key = result.1 := by
  simp only [step, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated]

/-- Previously captured root references keep the exact same private value after any later adaptive root program. -/
theorem program_preserves {Value : Type} (hmac : HmacSha512)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Spec Value)
    (before : State) (result : Value × State) (prior : Valid hmac before)
    (supported : result ∈ support ((simulateQ (step hmac) work).run before))
    (key : Key) (used : key ∈ before.used) :
    key ∈ result.2.used ∧ result.2.roots key = before.roots key :=
  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program hmac work before result prior supported).2 key used

/-- A just-recorded callback reply remains the interpretation of its same reference after any later adaptive callbacks. -/
theorem callback_preserves {Value : Type} (hmac : HmacSha512) (key : Key) (before middle : State) (reply : RootValue)
    (called : (reply, middle) ∈ support ((step hmac key).run before))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Spec Value)
    (result : Value × State) (prior : Valid hmac before)
    (continued : result ∈ support ((simulateQ (step hmac) work).run middle)) :
    result.2.roots key = reply := by
  have recorded := step_record hmac key before (reply, middle) called
  have valid := (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid hmac key before (reply, middle) prior called).1
  exact (program_preserves hmac work middle result valid continued key recorded.1).2.trans recorded.2

#guard_full_output_values callback_preserves includes [step_record, program_preserves, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid]
#guard_full_output_values program_preserves includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.step_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.step_record


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.program_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.program_preserves


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.callback_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.callback_preserves

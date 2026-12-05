-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore
/-! The retained one-use token and actual root memo share the same stable symbolic reference. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoToken
open RegistrationNativeSecretWord (Key)
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (Valid step)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (RootValue)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore (reference)
variable {World : Type}

/-- A real root callback followed by successful retention records that exact key at the actual handle; arbitrary later root queries preserve its reply and every live token's memo association. -/
theorem retain_and_continue {Value : Type} (hmac : HmacSha512) (key : Key)
    (before middle : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (reply : RootValue)
    (store after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (handle : Nat)
    (prior : Valid hmac before)
    (references : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before store)
    (called : (reply, middle) ∈ support ((step hmac key).run before))
    (sameKey : ready.reference = key)
    (retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready store = .ok (some handle, after))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Spec Value)
    (result : Value × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (continued : result ∈ support ((simulateQ (step hmac) work).run middle)) :
    handle = store.sessions.length ∧ reference after handle = some key ∧ result.2.roots key = reply ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced result.2 after := by
  have kept := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid hmac key before (reply, middle) prior called
  have recorded := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.step_record hmac key before (reply, middle) called
  have existing : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced middle store := by
    intro old present
    exact (kept.2 old.reference (references old present)).1
  have retainedRefs := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain middle ready store
    (.ok (some handle, after)) existing (sameKey ▸ recorded.1) retained
  have finish := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program hmac work middle result kept.1 continued
  have actual := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference ready store after handle retained
  refine ⟨actual.1, ?_, ?_, ?_⟩
  · simpa only [sameKey] using actual.2
  · exact (finish.2 key recorded.1).2.trans recorded.2
  · intro old present
    exact (finish.2 old.reference (retainedRefs old present)).1

#guard_full_output_values retain_and_continue includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.step_record]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoToken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoToken.retain_and_continue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoToken.retain_and_continue

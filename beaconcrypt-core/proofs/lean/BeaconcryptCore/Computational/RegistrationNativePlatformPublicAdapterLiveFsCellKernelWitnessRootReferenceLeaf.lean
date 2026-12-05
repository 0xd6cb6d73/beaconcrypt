-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback
/-! The actual root-reference controller consumes only callback presence while its private memo reconstructs the native completion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootReferenceLeaf
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback (callback render)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (request key resume interpret record)

/-- On each supported callback, the actual pending resume is exactly the private interpretation of the reference-only completion. -/
theorem callback_resume (hmac : HmacSha512) (pending : agreement.RootKdfPending) (word : Word)
    (before : State) (result : Option Key × State)
    (supported : result ∈ support ((callback hmac (request pending) word).run before)) :
    pending.resume (render result) = .ok (interpret result.2.roots (resume pending word result.1.isSome)) := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request pending)
  · simp only [callback, StateT.run, admitted, ↓reduceIte, support_map, Set.mem_image] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    have exactResume := RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_some pending word
      (actual.2.roots (key pending word)) actual.2.roots
    simpa only [render, Option.isSome_some, record, Function.update_eq_self, key] using exactResume
  · simp only [callback, StateT.run, admitted, ↓reduceIte, mem_support_pure_iff] at supported
    cases supported
    exact RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_none pending word before.roots

/-- The real changed-root callback and reference-only completion have the same distribution and exact root-cache poststate. -/
theorem callback_distribution (hmac : HmacSha512) (pending : agreement.RootKdfPending) (word : Word) (before : State) :
    (fun result => (.ok (interpret result.2.roots (resume pending word result.1.isSome)), result.2.cache)) <$>
      (callback hmac (request pending) word).run before =
    (fun result => (pending.resume result.1, result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request pending, word)).run before.cache := by
  calc
    _ = (fun result => (pending.resume (render result), result.2.cache)) <$> (callback hmac (request pending) word).run before := by
      apply PqxdhDeploymentEnvironmentReal.map_congr_support
      intro result supported
      rw [callback_resume hmac pending word before result supported]
    _ = _ := by
      rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source]
      simp only [Functor.map_map]

#guard_full_output_values callback_distribution includes [callback_resume, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source]

#guard_full_output_values callback_resume includes [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_some,
  RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_none]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootReferenceLeaf


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootReferenceLeaf.callback_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootReferenceLeaf.callback_resume


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootReferenceLeaf.callback_distribution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootReferenceLeaf.callback_distribution

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState
/-! Actual uniform-root callbacks return only an opaque reference to the internal client and keep the root in the private memo. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State Valid step)

/-- The client receives presence and the literal request/Word key, never the root value. -/
noncomputable def callback (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) : StateT State ProbComp (Option Key) := fun before =>
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
    (fun result => (some (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word), result.2)) <$>
      (step hmac (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word)).run before
  else pure (none, before)

/-- The private source reconstructs a root only for a present reference. -/
def render (result : Option Key × State) : core.option.Option RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.RootValue :=
  match result.1 with
  | none => .None
  | some key => .Some (result.2.roots key)

/-- Private interpretation gives the exact actual uniform-mode callback reply and cache, including malformed refusal. -/
theorem callback_source (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) (before : State) :
    (fun result => (render result, result.2.cache)) <$> (callback hmac request word).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request, word)).run before.cache := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.word_root]
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · simp only [admitted, ↓reduceIte, callback, StateT.run, step, Functor.map_map,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated, render, Function.update_self]
    change _ = (core.option.Option.Some <$> RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root hmac
      (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word)).run before.cache
    rw [StateT.run_map]
    rfl
  · simp only [admitted, ↓reduceIte, callback, StateT.run, map_pure, render]
    change _ = (pure core.option.Option.None : StateT _ ProbComp _).run before.cache
    rw [StateT.run_pure]


/-- Every returned reference has actually been entered in the reached memo; refusal adds nothing. -/
theorem callback_used (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State) (result : Option Key × State) (supported : result ∈ support ((callback hmac request word).run before)) :
    ∀ key, result.1 = some key → key ∈ result.2.used := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · simp only [callback, StateT.run, admitted, ↓reduceIte, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    intro key found
    cases Option.some.inj found
    exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.step_record hmac _ before actual called).1
  · simp only [callback, StateT.run, admitted, ↓reduceIte, mem_support_pure_iff] at supported
    cases supported
    intro key impossible
    cases impossible

/-- The private memo remains valid on every successful callback or literal refusal. -/
theorem callback_valid (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State) (result : Option Key × State) (prior : Valid hmac before)
    (supported : result ∈ support ((callback hmac request word).run before)) : Valid hmac result.2 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · simp only [callback, StateT.run, admitted, ↓reduceIte, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid hmac _ before actual prior called).1
  · simp only [callback, StateT.run, admitted, ↓reduceIte, mem_support_pure_iff] at supported
    cases supported
    exact prior

/-- Every callback preserves all earlier recorded keys and their values, including refusal and repeated keys. -/
theorem callback_keeps (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State) (result : Option Key × State) (prior : Valid hmac before)
    (supported : result ∈ support ((callback hmac request word).run before)) :
    Valid hmac result.2 ∧ ∀ key, key ∈ before.used → key ∈ result.2.used ∧ result.2.roots key = before.roots key := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · simp only [callback, StateT.run, admitted, ↓reduceIte, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid hmac _ before actual prior called
  · simp only [callback, StateT.run, admitted, ↓reduceIte, mem_support_pure_iff] at supported
    cases supported
    exact ⟨prior, fun _ used => ⟨used, rfl⟩⟩

#guard_full_output_values callback_keeps includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid]

#guard_full_output_values callback_source includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.word_root]
#guard_full_output_values callback_used includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemo.step_record]
#guard_full_output_values callback_valid includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.render


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_used' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_used


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_valid


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps

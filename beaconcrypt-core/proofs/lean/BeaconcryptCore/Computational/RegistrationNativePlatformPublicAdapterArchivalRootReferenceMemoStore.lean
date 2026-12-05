-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo
/-! The private root-reference map is coherent with the concrete uniform-side memo. Recording a fresh result preserves every earlier live reference value, including repeated symbolic keys; no input, public-key or root-output injectivity is assumed. This bookkeeping state remains private to source restoration and is not a cryptographic observer interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore
open RegistrationNativeSecretWord (Key)
open PqxdhSecretInputKdf
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (RootValue root Known)

/-- Updating the private root map after an actual lookup cannot rewrite any previously recorded reference value. -/
theorem roots_stable (hmac : HmacSha512) (roots : Roots) (key previous : Key)
    (cache : RootOracle.QueryCache) (result : RootValue × RootOracle.QueryCache)
    (known : Known hmac cache previous (roots previous))
    (supported : result ∈ support ((root hmac key).run cache)) :
    Function.update roots key result.1 previous = roots previous := by
  by_cases same : previous = key
  · subst previous
    rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.known_reply hmac cache key (roots key) known,
      mem_support_pure_iff] at supported
    cases supported
    exact Function.update_self key (roots key) roots
  · exact Function.update_of_ne same result.1 roots

structure State where
  cache : RootOracle.QueryCache
  roots : Roots
  used : List Key

def Valid (hmac : HmacSha512) (before : State) : Prop :=
  ∀ key, key ∈ before.used → Known hmac before.cache key (before.roots key)

def updated (before : State) (key : Key) (result : RootValue × RootOracle.QueryCache) : State :=
  ⟨result.2, Function.update before.roots key result.1, key :: before.used⟩

noncomputable def step (hmac : HmacSha512) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Spec (StateT State ProbComp) := fun key before =>
  (fun result => (result.1, updated before key result)) <$> (root hmac key).run before.cache

/-- Recording an actual root result maintains the interpretation of every earlier reference and the new one in the same private memo. -/
theorem updated_valid (hmac : HmacSha512) (key : Key) (before : State)
    (result : RootValue × RootOracle.QueryCache) (prior : Valid hmac before)
    (supported : result ∈ support ((root hmac key).run before.cache)) : Valid hmac (updated before key result) := by
  intro previous recorded
  rcases List.mem_cons.mp recorded with same | old
  · subst previous
    simp only [updated, Function.update_self]
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_known hmac key before.cache result supported
  · change Known hmac result.2 previous (Function.update before.roots key result.1 previous)
    rw [roots_stable hmac before.roots key previous before.cache result (prior previous old) supported]
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.known_keeps
      hmac before.cache result.2 previous (before.roots previous) (prior previous old)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_cache hmac key before.cache result supported)

/-- Every actual recorded root step maintains coherence and preserves all roots referenced before the query. -/
theorem step_valid (hmac : HmacSha512) (key : Key) (before : State)
    (result : RootValue × State) (prior : Valid hmac before)
    (supported : result ∈ support ((step hmac key).run before)) :
    Valid hmac result.2 ∧ ∀ previous, previous ∈ before.used →
      previous ∈ result.2.used ∧ result.2.roots previous = before.roots previous := by
  simp only [step, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  refine ⟨updated_valid hmac key before actual prior called, ?_⟩
  intro previous recorded
  exact ⟨List.mem_cons_of_mem _ recorded,
    roots_stable hmac before.roots key previous before.cache actual (prior previous recorded) called⟩

/-- Every adaptive root-reference execution preserves all previously retained root values and coherent new references. -/
theorem program {A : Type} (hmac : HmacSha512)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Spec A)
    (before : State) (result : A × State) (prior : Valid hmac before)
    (supported : result ∈ support ((simulateQ (step hmac) work).run before)) :
    Valid hmac result.2 ∧ ∀ previous, previous ∈ before.used →
      previous ∈ result.2.used ∧ result.2.roots previous = before.roots previous := by
  refine PqxdhRecordLiftFlat.support_keep_oracle (step hmac)
    (fun current => Valid hmac current ∧ ∀ previous, previous ∈ before.used →
      previous ∈ current.used ∧ current.roots previous = before.roots previous)
    ?_ work before ⟨prior, fun _ recorded => ⟨recorded, rfl⟩⟩ result supported
  intro key current maintained actual called
  have kept := step_valid hmac key current actual maintained.1 called
  refine ⟨kept.1, ?_⟩
  intro previous recorded
  have old := maintained.2 previous recorded
  have next := kept.2 previous old.1
  exact ⟨next.1, next.2.trans old.2⟩

def cold (cache : RootOracle.QueryCache) (roots : Roots) : State := ⟨cache, roots, []⟩

private theorem cold_valid (hmac : HmacSha512) (cache : RootOracle.QueryCache) (roots : Roots) :
    Valid hmac (cold cache roots) := by
  intro _ recorded
  cases recorded

/-- Cold reference execution derives coherence internally from the actual concrete memo, with no supplied initial cache-consistency policy. -/
theorem cold_program {A : Type} (hmac : HmacSha512)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Spec A)
    (cache : RootOracle.QueryCache) (roots : Roots) (result : A × State)
    (supported : result ∈ support ((simulateQ (step hmac) work).run (cold cache roots))) : Valid hmac result.2 :=
  (program hmac work (cold cache roots) result (cold_valid hmac cache roots) supported).1

/-- Private coherence bookkeeping adds no draw to the concrete root memo's 32-byte coin cap. -/
theorem step_bound (hmac : HmacSha512) (key : Key) (before : State) :
    ((step hmac key).run before).IsTotalQueryBound 32 := by
  simpa only [step, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root_bound hmac key before.cache

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.roots_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.roots_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated_valid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_bound

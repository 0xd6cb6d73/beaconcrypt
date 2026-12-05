-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore
/-! The actual uniform-side root-reference leaf is interpreted by the same private root memo and map. Admission failure keeps the original None/false reply; successful queries update only the real root cache and reached reference history. The public leaf returns only presence. This does not expose private bookkeeping to an observer or establish independence of the entire continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource
open PqxdhSecretInputKdf
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State Valid step)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots request key record)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram (Spec present)

private theorem map_apply {S A B : Type} (change : A → B) (work : StateT S ProbComp A) (before : S) :
    (change <$> work) before = Prod.map change id <$> work before := StateT.run_map change work before

private theorem pure_apply {S A : Type} (value : A) (before : S) :
    (pure value : StateT S ProbComp A) before = pure (value, before) := rfl

noncomputable def source (hmac : HmacSha512) : QueryImpl Spec (StateT State ProbComp) := fun selected before =>
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1) then
    (fun result => (true, result.2)) <$> (step hmac (key selected.1 selected.2)).run before
  else pure (false, before)

def observe (result : Bool × State) : (Bool × Roots) × RootOracle.QueryCache :=
  ((result.1, result.2.roots), result.2.cache)

/-- This presence-only interpreter has the exact actual WordUniformRoot reply, root-map update and persistent cache marginal; no source equation is assumed. -/
theorem source_eq (hmac : HmacSha512) (selected : Spec.Domain) (before : State) :
    observe <$> (source hmac selected).run before = (do
      let actual ← (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request selected.1, selected.2)).run before.cache
      pure ((present actual.1, record selected.1 selected.2 actual.1 before.roots), actual.2)) := by
  unfold source
  simp only [StateT.run]
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.word_root]
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · simp only [admitted, ite_true, map_apply, step, StateT.run,
      Functor.map_map, bind_map_left, observe,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.updated,
      present, record, key]
    simp only [Prod.map_def, id_eq, map_eq_bind_pure_comp, Function.comp_def]
  · simp only [admitted, ite_false, pure_apply, map_pure, pure_bind,
      observe, present, record]

/-- Every actual presence query keeps all earlier reference meanings and records a coherent successful root, including refusal. -/
theorem source_valid (hmac : HmacSha512) (selected : Spec.Domain) (before : State)
    (result : Bool × State) (prior : Valid hmac before)
    (supported : result ∈ support ((source hmac selected).run before)) :
    Valid hmac result.2 ∧ ∀ previous, previous ∈ before.used →
      previous ∈ result.2.used ∧ result.2.roots previous = before.roots previous := by
  unfold source at supported
  simp only [StateT.run] at supported
  split at supported
  · rw [support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_valid hmac _ before actual prior called
  · rw [mem_support_pure_iff] at supported
    cases supported
    exact ⟨prior, fun _ recorded => ⟨recorded, rfl⟩⟩

/-- Presence-only interpretation and private history bookkeeping add no draw to the actual 32-byte root miss cap. -/
theorem source_bound (hmac : HmacSha512) (selected : Spec.Domain) (before : State) :
    ((source hmac selected).run before).IsTotalQueryBound 32 := by
  unfold source
  simp only [StateT.run]
  split
  · simpa only [IsTotalQueryBound, isQueryBound_map_iff, StateT.run] using
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step_bound hmac _ before
  · trivial

noncomputable def original (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT RootOracle.QueryCache ProbComp)) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT RootOracle.QueryCache ProbComp)
  | (.root query, word) => RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (query, word)
  | query => other query

/-- The original reference-source AST has exactly this concrete uniform memo marginal; all unrelated original primitive interpretations are retained. -/
theorem program_source (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT RootOracle.QueryCache ProbComp))
    (selected : Spec.Domain) (before : State) :
    observe <$> (source hmac selected).run before =
      (simulateQ (original hmac other)
        ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.source selected).run before.roots)).run before.cache := by
  rw [source_eq]
  change _ = ((fun reply => (present reply, record selected.1 selected.2 reply before.roots)) <$>
    RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request selected.1, selected.2)).run before.cache
  rw [StateT.run_map]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

/-- Every adaptive root-reference execution preserves all previously retained root values and coherent new references. -/
theorem program {A : Type} (hmac : HmacSha512)
    (work : OracleComp Spec A)
    (before : State) (result : A × State) (prior : Valid hmac before)
    (supported : result ∈ support ((simulateQ (source hmac) work).run before)) :
    Valid hmac result.2 ∧ ∀ previous, previous ∈ before.used →
      previous ∈ result.2.used ∧ result.2.roots previous = before.roots previous := by
  refine PqxdhRecordLiftFlat.support_keep_oracle (source hmac)
    (fun current => Valid hmac current ∧ ∀ previous, previous ∈ before.used →
      previous ∈ current.used ∧ current.roots previous = before.roots previous)
    ?_ work before ⟨prior, fun _ recorded => ⟨recorded, rfl⟩⟩ result supported
  intro key current maintained actual called
  have kept := source_valid hmac key current actual maintained.1 called
  refine ⟨kept.1, ?_⟩
  intro previous recorded
  have old := maintained.2 previous recorded
  have next := kept.2 previous old.1
  exact ⟨next.1, next.2.trans old.2⟩
/-- Cold execution of the actual admitted/refused presence service derives memo coherence internally, with no incoming reference-consistency premise. -/
theorem cold_program {A : Type} (hmac : HmacSha512) (work : OracleComp Spec A)
    (cache : RootOracle.QueryCache) (roots : Roots) (result : A × State)
    (supported : result ∈ support ((simulateQ (source hmac) work).run
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots))) : Valid hmac result.2 :=
  (program hmac work _ result (by intro _ recorded; cases recorded) supported).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_valid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.cold_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.cold_program

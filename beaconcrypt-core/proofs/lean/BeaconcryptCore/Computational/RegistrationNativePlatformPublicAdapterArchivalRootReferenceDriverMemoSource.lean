-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo
/-! The coherent root-reference driver has the exact original uniform-root source marginal. The private projection retains the root map, the same persistent root cache and the entire unrelated native/primitive state. It forgets only proof bookkeeping, and is not an external primitive observer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource
open PqxdhSecretInputKdf
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec)
variable {S A : Type}

private theorem map_apply {T X Y : Type} (change : X → Y) (work : StateT T ProbComp X) (before : T) :
    (change <$> work) before = Prod.map change id <$> work before := StateT.run_map change work before

noncomputable def original (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp)) :
    QueryImpl Old (StateT (RootOracle.QueryCache × S) ProbComp)
  | (.root request, word) => fun before => (fun actual => (actual.1, (actual.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request, word)).run before.1
  | query => fun before => (fun actual => (actual.1, (before.1, actual.2))) <$> (other query).run before.2

noncomputable def source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp)) :
    QueryImpl Spec (StateT (Roots × (RootOracle.QueryCache × S)) ProbComp) := fun query before =>
  (fun actual => (actual.1.1, (actual.1.2, actual.2))) <$>
    (simulateQ (original hmac other)
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source query).run before.1)).run before.2

def project (before : State × S) : Roots × (RootOracle.QueryCache × S) :=
  (before.1.roots, (before.1.cache, before.2))

/-- The root leaf preserves the exact original presence reply, root-map update, root cache and complete primitive state. -/
theorem root_source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State × S) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other (.inl selected)).run before =
      (source hmac other (.inl selected)).run (project before) := by
  have coupled := congrArg (fun work => (fun actual =>
    (actual.1.1, (actual.1.2, (actual.2, before.2)))) <$> work)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_eq hmac selected before.1)
  simp only [source, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source,
    QueryImpl.add_apply_inl,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.source,
    simulateQ_map, simulateQ_spec_query, original, StateT.run, map_apply,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.observe,
    Functor.map_map, map_bind, map_pure, project,
    Prod.map_def, id_eq] at coupled ⊢
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using coupled

private theorem query_source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (query : Spec.Domain) (allowed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed query)
    (before : State × S) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other query).run before =
      (source hmac other query).run (project before) := by
  cases query with
  | inl selected => exact root_source hmac other selected before
  | inr selected =>
    rcases selected with ⟨request, word⟩
    cases request
    case root request => exact allowed.elim
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler,
        source, project, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source,
        QueryImpl.add_apply_inr, RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track,
        simulateQ_map, simulateQ_spec_query, original, StateT.run, map_apply, Functor.map_map,
        Prod.map_def, id_eq]

/-- The complete allowed reference-source AST retains its full root-map, persistent-cache and native-state marginal. -/
theorem program_source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec A)
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed)
    (before : State × S) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other) work).run before =
      (simulateQ (source hmac other) work).run (project before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
  | query_bind query next ih =>
    obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← query_source hmac other query head before, bind_map_left]
    exact bind_congr fun actual => ih actual.1 (tail actual.1) actual.2

/-- Forgetting only the auxiliary reached-key history yields the original root-reference source program under the actual uniform-root interpreter. -/
theorem program_ast_source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec A)
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed)
    (before : State × S) :
    (fun actual => ((actual.1, actual.2.1.roots), (actual.2.1.cache, actual.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other) work).run before =
      (simulateQ (original hmac other)
        ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run before.1.roots)).run
          (before.1.cache, before.2) := by
  have projected := program_source hmac other work allowed before
  have flattened := simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (original hmac other) RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work
    before.1.roots (before.1.cache, before.2)
  change _ = (fun actual => ((actual.1, actual.2.1), actual.2.2)) <$>
    (simulateQ (source hmac other) work).run (project before) at flattened
  rw [← projected] at flattened
  simpa only [Functor.map_map, Prod.map_def, project, id_eq] using flattened.symm

/-- The actual whole bounded Word agreement, including its native result and both private poststates, is recovered from the same coherent reference memo. -/
theorem drive_source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : State × S) :
    (fun actual =>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.observe actual.2.1.roots actual.1,
        actual.2.1.roots), (actual.2.1.cache, actual.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before =
      (simulateQ (original hmac other)
        ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel frame)).run before.1.roots)).run
            (before.1.cache, before.2) := by
  have reference := program_ast_source hmac other
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_allowed fuel frame) before
  have mapped := congrArg (fun work => (fun actual =>
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.observe actual.1.2 actual.1.1,
      actual.1.2), actual.2)) <$> work) reference
  have native := congrArg (fun work => (simulateQ (original hmac other) work).run (before.1.cache, before.2))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive_source fuel frame before.1.roots)
  simp only [simulateQ_map, StateT.run_map] at native
  simpa only [Functor.map_map] using mapped.trans native

/-- Literal admission and the full source driver have the same native result and persistent memo/cache state, including refused admission. -/
theorem admission_source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (entry : RustM agreement.AgreementEffect) (word : RegistrationNativeSecretWord.Word)
    (before : State × S) :
    (fun actual =>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.observe actual.2.1.roots actual.1,
        actual.2.1.roots), (actual.2.1.cache, actual.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word)).run before =
      (simulateQ (original hmac other)
        ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word entry)
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel))).run before.1.roots)).run
              (before.1.cache, before.2) := by
  cases entry with
  | ok phase => exact drive_source hmac other fuel ⟨phase, word⟩ before
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
      simulateQ_pure, StateT.run_pure, map_pure,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.observe]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_ast_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_ast_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.drive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.drive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.admission_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.admission_source

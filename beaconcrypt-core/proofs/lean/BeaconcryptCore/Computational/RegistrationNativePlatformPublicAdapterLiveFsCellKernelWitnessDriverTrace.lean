-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource
/-! The literal root-reference agreement driver maintains private symbolic callback observations and erases to its existing source execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State Valid)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace (Trace Used)
variable {S Value : Type}

abbrev Store := (State × Trace) × S

def project (before : Store (S := S)) : State × S := (before.1.1, before.2)

/-- The actual driver sees only a presence bit; the occurrence reference stays in private trace state. -/
noncomputable def handler (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp)) : QueryImpl Spec (StateT (Store (S := S)) ProbComp)
  | .inl selected => fun before => (fun result => (result.1.isSome, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler hmac
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) selected.2).run before.1
  | .inr query => fun before => (fun result => (result.1, (before.1, result.2))) <$> (other query).run before.2

/-- Each reached driver query forgets precisely the private trace and retains the entire existing memo and primitive state. -/
theorem query_forget (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (query : Spec.Domain) (before : Store (S := S)) :
    Prod.map id project <$> (handler hmac other query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other query).run (project before) := by
  cases query with
  | inl selected =>
    have eq := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_forget hmac selected.1 selected.2 before.1
    simp only [handler, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run,
      Functor.map_map, Prod.map_def, project, id_eq] at ⊢
    simpa only [StateT.run, Functor.map_map] using congrArg (Functor.map (fun result => (result.1, (result.2, before.2)))) eq
  | inr query => simp [handler, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler,
      StateT.run, Functor.map_map, Prod.map_def, project]

/-- The complete adaptive driver retains the exact existing source distribution when only the private occurrence trace is omitted. -/
theorem program_forget (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec Value) (before : Store (S := S)) :
    Prod.map id project <$> (simulateQ (handler hmac other) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other) work).run (project before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project _ work before
  intro query current
  exact query_forget hmac other query current

/-- Every actual driver query preserves coherent memo values and guarantees that every observed reference is recorded. -/
theorem query_invariant (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (query : Spec.Domain) (before : Store (S := S)) (result : Spec.Range query × Store (S := S))
    (valid : Valid hmac before.1.1) (used : Used before.1.1 before.1.2)
    (supported : result ∈ support ((handler hmac other query).run before)) :
    Valid hmac result.2.1.1 ∧ Used result.2.1.1 result.2.1.2 := by
  cases query with
  | inl selected =>
    simp only [handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_invariant hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) selected.2 before.1 actual valid used called
  | inr query =>
    simp only [handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact ⟨valid, used⟩

/-- Arbitrary adaptive execution of the actual reference-driver interface preserves the private callback-reference invariant. -/
theorem program_invariant (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec Value) (before : Store (S := S)) (result : Value × Store (S := S))
    (valid : Valid hmac before.1.1) (used : Used before.1.1 before.1.2)
    (supported : result ∈ support ((simulateQ (handler hmac other) work).run before)) :
    Valid hmac result.2.1.1 ∧ Used result.2.1.1 result.2.1.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query (handler hmac other)
    (fun current => Valid hmac current.1.1 ∧ Used current.1.1 current.1.2)
    (fun query current prior reached called => query_invariant hmac other query current reached prior.1 prior.2 called)
    work before ⟨valid, used⟩ result supported

/-- The literal bounded agreement driver has the original complete uniform-root source marginal while recording only private references. -/
theorem drive_source (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame) (before : Store (S := S)) :
    (fun actual =>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.observe actual.2.1.1.roots actual.1,
        actual.2.1.1.roots), (actual.2.1.1.cache, actual.2.2))) <$>
      (simulateQ (handler hmac other) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.original hmac other)
        ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel frame)).run before.1.1.roots)).run
            (before.1.1.cache, before.2) := by
  have law := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.drive_source hmac other fuel frame (project before)
  rw [← program_forget hmac other (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame) before] at law
  simpa only [Functor.map_map, Prod.map_def, project, id_eq] using law

/-- The actual driver produces only memo-recorded completion references and keeps every observed reference valid. -/
theorem drive_rooted (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame) (before : Store (S := S))
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × Store (S := S))
    (valid : Valid hmac before.1.1) (used : Used before.1.1 before.1.2)
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.OutcomeRooted result.2.1.1 result.1 ∧
      Valid hmac result.2.1.1 ∧ Used result.2.1.1 result.2.1.2 := by
  have projected : (result.1, project result.2) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run (project before)) := by
    rw [← program_forget hmac other (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame) before]
    simp only [support_map, Set.mem_image]
    exact ⟨result, supported, rfl⟩
  have rooted := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.drive hmac other fuel frame (project before)
    (result.1, project result.2) projected
  have invariant := program_invariant hmac other (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame) before result valid used supported
  exact ⟨rooted, invariant⟩

/-- The actual driver derives these invariants from its empty observation and cold memo, with no initial coherence premise. -/
theorem drive_cold (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache) (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) (extra : S)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × Store (S := S))
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run
        ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, []), extra))) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.OutcomeRooted result.2.1.1 result.1 ∧
      Valid hmac result.2.1.1 ∧ Used result.2.1.1 result.2.1.2 := by
  apply drive_rooted hmac other fuel frame _ result ?_ ?_ supported
  · intro key impossible
    cases impossible
  · intro key impossible
    cases impossible

/-- Literal Server or Beacon admission keeps every private observation and records every returned completion reference. -/
theorem admission_rooted (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (entry : RustM agreement.AgreementEffect) (word : RegistrationNativeSecretWord.Word) (before : Store (S := S))
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × Store (S := S))
    (valid : Valid hmac before.1.1) (used : Used before.1.1 before.1.2)
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word)).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.OutcomeRooted result.2.1.1 result.1 ∧
      Valid hmac result.2.1.1 ∧ Used result.2.1.1 result.2.1.2 := by
  have projected : (result.1, project result.2) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word)).run (project before)) := by
    rw [← program_forget hmac other (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word) before]
    simp only [support_map, Set.mem_image]
    exact ⟨result, supported, rfl⟩
  have rooted := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.admission hmac other fuel entry word (project before)
    (result.1, project result.2) projected
  have invariant := program_invariant hmac other (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word) before result valid used supported
  exact ⟨rooted, invariant⟩

#guard_full_output_values admission_rooted includes [program_forget, program_invariant, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.admission]

#guard_full_output_values drive_cold includes [drive_rooted]

#guard_full_output_values drive_rooted includes [program_forget, program_invariant, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.drive]

#guard_full_output_values drive_source includes [program_forget, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.drive_source]

#guard_full_output_values program_invariant includes [query_invariant]
#guard_full_output_values query_invariant includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_invariant]

#guard_full_output_values program_forget includes [query_forget]
#guard_full_output_values query_forget includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_forget]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.project


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.query_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.query_forget


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.program_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.program_forget


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.query_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.query_invariant


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.program_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.program_invariant


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.drive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.drive_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.drive_rooted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.drive_rooted


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.drive_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.drive_cold


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.admission_rooted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.admission_rooted

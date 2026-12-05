-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry
/-! Agreement-driver root references are associated with the same concrete private root memo. The original primitive service keeps its full separate state; root presence is interpreted by the actual uniform-side service. This membership bookkeeping does not give an observer either private state or establish hidden-cell independence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo
open PqxdhSecretInputKdf
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State Valid)
variable {S A : Type}

private theorem map_apply {T X Y : Type} (change : X → Y) (work : StateT T ProbComp X) (before : T) :
    (change <$> work) before = Prod.map change id <$> work before := StateT.run_map change work before

noncomputable def handler (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp)) :
    QueryImpl Spec (StateT (State × S) ProbComp)
  | .inl selected => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run before.1
  | .inr query => fun before => (fun result => (result.1, (before.1, result.2))) <$> (other query).run before.2

private theorem source_member (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State) (result : Bool × State)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac selected).run before))
    (present : result.1 = true) :
    RegistrationNativePlatformPublicAdapterArchivalRootReference.key selected.1 selected.2 ∈ result.2.used := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source at supported
  simp only [StateT.run] at supported
  split at supported
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.step,
      StateT.run, Functor.map_map, support_map] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact List.mem_cons_self
  · rw [mem_support_pure_iff] at supported
    cases supported
    cases present

private theorem old_program (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Old A) (before : State × S) (result : A × (State × S))
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift work)).run before)) :
    result.2.1 = before.1 := by
  rw [← QueryImpl.simulateQ_compose] at supported
  refine PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => current.1 = before.1)
    ?_ work before rfl result supported
  intro query current prior actual called
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift,
    simulateQ_spec_query, handler, StateT.run, support_map] at called
  obtain ⟨reply, _queried, same⟩ := called
  cases same
  exact prior

def Rooted (memo : State) : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion → Prop
  | .rejected _ => True
  | .server ready => ready.reference ∈ memo.used
  | .beacon ready => ready.reference ∈ memo.used

/-- The actual reference root leaf produces only Server/Beacon references recorded by that same memo query. -/
theorem root_program (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (before : State × S)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion × (State × S))
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before)) :
    Rooted result.2.1 result.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
    handler, StateT.run, map_apply, Functor.map_map, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  change Rooted actual.2 (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word actual.1)
  cases marked : actual.1 with
  | false =>
    cases candidate : pending.candidate <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
        Bool.false_eq_true, ite_false, candidate, Rooted]
  | true =>
    have witnessed := source_member hmac (pending, word) before.1 actual called marked
    cases candidate : pending.candidate <;>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
        marked, ite_true, candidate, Rooted] using witnessed

def OutcomeRooted (memo : State) : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome → Prop
  | .ok (.completed _ completion) => Rooted memo completion
  | _ => True

/-- Every completed root-reference driver result belongs to the same concrete memo; failures and unfinished source phases remain unchanged. -/
theorem drive (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : State × S)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × (State × S))
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    OutcomeRooted result.2.1 result.1 := by
  induction fuel generalizing frame before result with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    trivial
  | succ fuel ih =>
    rcases frame with ⟨phase, word⟩
    cases phase
    case RootKdf pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact root_program hmac other _ word before actual called
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, after⟩, _called, rest⟩ := supported
      cases reply with
      | ok next => exact ih next after result rest
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        trivial
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        trivial

private theorem query_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (query : Spec.Domain) (before : State × S) (result : Spec.Range query × (State × S))
    (prior : Valid hmac before.1)
    (supported : result ∈ support ((handler hmac other query).run before)) :
    Valid hmac result.2.1 ∧ ∀ previous, previous ∈ before.1.used →
      previous ∈ result.2.1.used ∧ result.2.1.roots previous = before.1.roots previous := by
  cases query with
  | inl selected =>
    simp only [handler, StateT.run, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source_valid
      hmac selected before.1 actual prior called
  | inr primitive =>
    simp only [handler, StateT.run, support_map] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact ⟨prior, fun _ recorded => ⟨recorded, rfl⟩⟩

/-- Adaptive agreement/native work preserves coherent memo entries and the exact value of every earlier reference. -/
theorem program (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec A) (before : State × S) (result : A × (State × S))
    (prior : Valid hmac before.1)
    (supported : result ∈ support ((simulateQ (handler hmac other) work).run before)) :
    Valid hmac result.2.1 ∧ ∀ previous, previous ∈ before.1.used →
      previous ∈ result.2.1.used ∧ result.2.1.roots previous = before.1.roots previous := by
  refine PqxdhRecordLiftFlat.support_keep_oracle (handler hmac other)
    (fun current => Valid hmac current.1 ∧ ∀ previous, previous ∈ before.1.used →
      previous ∈ current.1.used ∧ current.1.roots previous = before.1.roots previous)
    ?_ work before ⟨prior, fun _ recorded => ⟨recorded, rfl⟩⟩ result supported
  intro query current maintained actual called
  have kept := query_keeps hmac other query current actual maintained.1 called
  refine ⟨kept.1, ?_⟩
  intro previous recorded
  have old := maintained.2 previous recorded
  have next := kept.2 previous old.1
  exact ⟨next.1, next.2.trans old.2⟩

/-- Literal Server or Beacon admission derives the reference receipt from the actual complete driver, including failed admission. -/
theorem admission (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (fuel : Nat) (entry : RustM agreement.AgreementEffect) (word : RegistrationNativeSecretWord.Word)
    (before : State × S)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × (State × S))
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word)).run before)) :
    OutcomeRooted result.2.1 result.1 := by
  cases entry with
  | ok phase => exact drive hmac other fuel ⟨phase, word⟩ before result supported
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    trivial

/-- Starting from the actual empty reference history derives memo coherence for any adaptive agreement/native work. -/
theorem cold_program (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp Spec A) (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) (source : S)
    (result : A × (State × S))
    (supported : result ∈ support ((simulateQ (handler hmac other) work).run
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots, source))) :
    Valid hmac result.2.1 :=
  (program hmac other work _ result (by intro _ recorded; cases recorded) supported).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.root_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.root_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.admission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.cold_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.cold_program

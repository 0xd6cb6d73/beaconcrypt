-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
/-! Prepending prior private collector roots changes no source query, reply, backend, clock, active command or callback opening. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
variable {n : Nat} {I KemSK E S Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def prepend (earlier : List (Root S)) (before : S × Trace S) : S × Trace S :=
  (before.1, { before.2 with roots := earlier ++ before.2.roots })

private theorem record_prepend (earlier : List (Root S))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (native : S) (before : S × Trace S) :
    (native, record query reply before.1 (prepend earlier before).2) =
      prepend earlier (native, record query reply before.1 before.2) := by
  cases query with
  | inl query => rfl
  | inr query =>
    cases query with
    | inl request => simp [record, prepend, List.append_assoc]
    | inr query => rfl

/-- One collector step is equivariant under prepending an arbitrary prior root history. -/
theorem query_prepend (earlier : List (Root S))
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S × Trace S) :
    Prod.map id (prepend earlier) <$> (handler implementation query).run before =
      (handler implementation query).run (prepend earlier before) := by
  simp only [handler, StateT.run, Functor.map_map]
  congr 1
  funext result
  change (result.1, prepend earlier (result.2, record query result.1 before.1 before.2)) =
    (result.1, (result.2, record query result.1 before.1 (prepend earlier before).2))
  congr 1
  exact (record_prepend earlier query result.1 result.2 before).symm

/-- Every adaptive source program is equivariant under the same private-history prefix. -/
theorem program_prepend (earlier : List (Root S))
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × Trace S) :
    Prod.map id (prepend earlier) <$> (simulateQ (handler implementation) work).run before =
      (simulateQ (handler implementation) work).run (prepend earlier before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (prepend earlier) (query_prepend earlier implementation) work before

/-- The extra Finish-stage tape is also preserved when earlier collector roots are prepended. -/
theorem annotated_low_prepend (earlier : List (Root S))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : S × Trace S)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) :
    Prod.map id (fun state => (prepend earlier state.1, state.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks implementation query).run (before, past) =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks implementation query).run (prepend earlier before, past) := by
  have law := program_prepend earlier implementation
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free setup checks query).run past)
    (before.1, enter query before.1 before.2)
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low, StateT.run, Functor.map_map]
  change _ = (fun result => (result.1.1, result.2, result.1.2)) <$>
    (simulateQ (handler implementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free setup checks query).run past)).run
        (prepend earlier (before.1, enter query before.1 before.2))
  rw [← law]
  simp only [Functor.map_map]
  rfl

/-- Reset only the accumulated collector roots, keeping the actual backend and all callback metadata. -/
def clear (before : S × Trace S) : S × Trace S := (before.1, {before.2 with roots := []})

/-- Any supported annotated callback can be rerun with an empty root history and the same exact reply, backend and stage tape. -/
theorem annotated_low_reset
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : S × Trace S)
    (past later : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, (after, later)) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks implementation query).run (before, past))) :
    ∃ fresh, (reply, (fresh, later)) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks implementation query).run (clear before, past)) ∧
      prepend before.2.roots fresh = after := by
  have same := annotated_low_prepend before.2.roots setup checks implementation query (clear before) past
  have initial : prepend before.2.roots (clear before) = before := by
    cases before with
    | mk native trace => cases trace; simp [prepend, clear]
  rw [initial] at same
  rw [← same, support_map, Set.mem_image] at supported
  obtain ⟨candidate, called, equal⟩ := supported
  rcases candidate with ⟨answer, fresh, tape⟩
  have replyEq := congrArg Prod.fst equal
  have stateEq := congrArg (fun result => result.2.1) equal
  have tapeEq := congrArg (fun result => result.2.2) equal
  simp only [Prod.map, id_eq] at replyEq stateEq tapeEq
  cases replyEq
  cases tapeEq
  exact ⟨fresh, called, stateEq⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.prepend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.prepend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.query_prepend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.query_prepend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.program_prepend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.program_prepend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.annotated_low_prepend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.annotated_low_prepend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.clear

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.annotated_low_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.annotated_low_reset

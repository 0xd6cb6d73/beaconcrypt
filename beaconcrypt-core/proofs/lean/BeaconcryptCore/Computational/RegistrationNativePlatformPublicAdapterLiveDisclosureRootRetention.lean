-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Every earlier private root-demand receipt remains at its exact earlier list position through actual source leaves, trusted boundary notes, complete low callbacks and arbitrary adaptive compiled clients. No source request, reply or random draw is added by this historical-retention proof. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector (Trace Root record enter handler low)
variable {n : Nat} {I KemSK E S A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Native := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Extended := RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec

def Prefix (earlier later : Trace S) : Prop := ∃ suffix, later.roots = earlier.roots ++ suffix

theorem refl (before : Trace S) : Prefix before before := ⟨[], (List.append_nil _).symm⟩

theorem trans {before middle after : Trace S} (first : Prefix before middle) (second : Prefix middle after) : Prefix before after := by
  obtain ⟨firstSuffix, firstEq⟩ := first
  obtain ⟨secondSuffix, secondEq⟩ := second
  exact ⟨firstSuffix ++ secondSuffix, by rw [secondEq, firstEq, List.append_assoc]⟩

/-- Actual native leaves either append their literal root receipt or retain the complete earlier list. -/
theorem record_prefix
    (query : (Native (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Native (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (native : S) (before : Trace S) : Prefix before (record query reply native before) := by
  unfold record
  split
  · exact ⟨[_], rfl⟩
  · exact refl before

/-- Capturing the actual callback opening does not clear or replace any earlier demand receipt. -/
theorem enter_prefix (query : Low.Domain) (native : S) (before : Trace S) : Prefix before (enter query native before) :=
  ⟨[], (List.append_nil _).symm⟩

/-- Every supported forwarded source leaf retains all earlier private receipts. -/
theorem query_prefix
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Native (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S × Trace S)
    (result : (Native (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × (S × Trace S))
    (supported : result ∈ support ((handler implementation query).run before)) : Prefix before.2 result.2.2 := by
  simp only [handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact record_prefix query actual.1 before.1 before.2

/-- Historical root occurrences survive arbitrary adaptive internal source continuations. -/
theorem program_prefix
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : S × Trace S) (result : A × (S × Trace S))
    (supported : result ∈ support ((simulateQ (handler implementation) work).run before)) : Prefix before.2 result.2.2 := by
  apply PqxdhRecordLiftFlat.support_keep_oracle (handler implementation)
    (fun current => Prefix before.2 current.2) _ work before (refl before.2) result supported
  intro query current prior actual called
  exact trans prior (query_prefix implementation query current actual called)

private theorem extended_query
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Extended (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S × Trace S)
    (result : (Extended (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × (S × Trace S))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.interpreter implementation query).run before)) :
    Prefix before.2 result.2.2 := by
  cases query with
  | inl query => exact query_prefix implementation query before result supported
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.interpreter, StateT.run,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact enter_prefix query before.1 before.2

/-- Private boundary notes and arbitrary extended source programs retain every earlier root occurrence. -/
theorem extended_program
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Extended (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : S × Trace S) (result : A × (S × Trace S))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.interpreter implementation) work).run before)) :
    Prefix before.2 result.2.2 := by
  apply PqxdhRecordLiftFlat.support_keep_oracle (RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.interpreter implementation)
    (fun current => Prefix before.2 current.2) _ work before (refl before.2) result supported
  intro query current prior actual called
  exact trans prior (extended_query implementation query current actual called)

/-- A whole current low callback preserves historical receipts through every malformed or failed source branch. -/
theorem low_prefix
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : Low.Domain) (before : S × Trace S) (result : Low.Range query × (S × Trace S))
    (supported : result ∈ support ((low setup checks implementation query).run before)) : Prefix before.2 result.2.2 :=
  trans (enter_prefix query before.1 before.2)
    (program_prefix implementation _ (before.1, enter query before.1 before.2) result supported)

/-- Arbitrary adaptive compiled low programs preserve the exact historical receipt prefix. -/
theorem compiled_prefix
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp Low A) (before : S × Trace S) (result : A × (S × Trace S))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.interpreter implementation)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.compile setup checks) work)).run before)) :
    Prefix before.2 result.2.2 :=
  extended_program implementation _ before result supported

/-- Every retained historical entry remains in the later list, independently of repeated request or root byte values. -/
theorem retained {before after : Trace S} (ordered : Prefix before after) (root : Root S) (present : root ∈ before.roots) : root ∈ after.roots := by
  obtain ⟨suffix, afterEq⟩ := ordered
  rw [afterEq]
  exact List.mem_append.mpr (.inl present)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.record_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.record_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.enter_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.enter_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.extended_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.extended_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.low_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.low_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.compiled_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.compiled_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained

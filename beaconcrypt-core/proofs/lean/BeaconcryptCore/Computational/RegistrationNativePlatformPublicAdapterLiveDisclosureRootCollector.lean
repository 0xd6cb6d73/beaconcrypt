-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness
/-! Private root-demand collection keeps the exact source callback ordinal, original low command, original192-byte root request and the actual pre-demand backend. It forwards every source query once with the same reply and full poststate. The collected data is analysis-only and never a disclosure reply or executable-adversary state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
variable {n : Nat} {I KemSK E S A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec

structure Root (S : Type) where
  sourceOrdinal : Nat
  callback : Option Low.Domain
  before : S
  request : agreement.RootKdfRequest
  reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request
  callbackStart : Option S

structure Trace (S : Type) where
  position : Nat := 0
  active : Option Low.Domain := none
  roots : List (Root S) := []
  opening : Option S := none

def begin (query : Low.Domain) (before : Trace S) : Trace S :=
  { before with position := before.position + 1, active := some query }

/-- Capturing the opening backend is private bookkeeping and performs no native get or other source call. -/
def enter (query : Low.Domain) (native : S) (before : Trace S) : Trace S :=
  { begin query before with opening := some native }

def record (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (native : S) (before : Trace S) : Trace S :=
  match query, reply with
  | .inr (.inl request), reply => { before with roots := before.roots ++
      [⟨before.position, before.active, native, request, reply, before.opening⟩] }
  | _, _ => before

noncomputable def handler
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × Trace S) ProbComp) :=
  fun query before => (fun result => (result.1, result.2, record query result.1 before.1 before.2)) <$>
    (implementation query).run before.1

/-- Collection forwards every actual source leaf exactly once and changes only its private trace. -/
theorem query_erase
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S × Trace S) :
    Prod.map id Prod.fst <$> ((handler implementation query).run before) = (implementation query).run before.1 := by
  simp only [handler, StateT.run, Functor.map_map]
  change id <$> (implementation query).run before.1 = _
  exact id_map _

/-- Complete adaptive root-aware source continuations retain their exact literal replies, physical state and randomness under private-collector erasure. -/
theorem program_erase
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A) (before : S × Trace S) :
    Prod.map id Prod.fst <$> (simulateQ (handler implementation) work).run before =
      (simulateQ implementation work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_erase implementation) work before

/-- A real reached honest root demand is tagged with the same current callback and pre-demand backend, including a native None reply. -/
theorem root_record
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (request : agreement.RootKdfRequest) (before : S × Trace S)
    (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (after : S × Trace S)
    (supported : (reply, after) ∈ support ((handler implementation (.inr (.inl request))).run before)) :
    after.2.roots = before.2.roots ++ [⟨before.2.position, before.2.active, before.1, request, reply, before.2.opening⟩] ∧
      (reply, after.1) ∈ support ((implementation (.inr (.inl request))).run before.1) := by
  simp only [handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact ⟨rfl, called⟩

noncomputable def low
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl Low (StateT (S × Trace S) ProbComp) := fun query before =>
  (simulateQ (handler implementation)
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)).run
      (before.1, enter query before.1 before.2)

/-- The private callback clock and command tag erase to the same actual current root-aware low callback, without inserting any native inspection query. -/
theorem low_erase
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : Low.Domain) (before : S × Trace S) :
    Prod.map id Prod.fst <$> ((low setup checks implementation query).run before) =
      (simulateQ implementation (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)).run before.1 :=
  program_erase implementation _ (before.1, enter query before.1 before.2)

/-- Arbitrary adaptive full low clients retain the entire original source execution when the private dependency collector is erased. -/
theorem low_program_erase
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp Low A) (before : S × Trace S) :
    Prod.map id Prod.fst <$> (simulateQ (low setup checks implementation) work).run before =
      (simulateQ (fun query => simulateQ implementation
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (low_erase setup checks implementation) work before


private theorem record_clock
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (native : S) (before : Trace S) :
    (record query reply native before).position = before.position ∧
      (record query reply native before).active = before.active := by
  unfold record
  split <;> exact ⟨rfl, rfl⟩

private theorem query_clock
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S × Trace S)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × (S × Trace S))
    (supported : result ∈ support ((handler implementation query).run before)) :
    result.2.2.position = before.2.position ∧ result.2.2.active = before.2.active := by
  simp only [handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  exact record_clock query actual.1 before.1 before.2

/-- Arbitrary internal native/root/HMAC computation preserves the source callback ordinal and active outer command. -/
theorem program_clock
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : S × Trace S) (result : A × (S × Trace S))
    (supported : result ∈ support ((simulateQ (handler implementation) work).run before)) :
    result.2.2.position = before.2.position ∧ result.2.2.active = before.2.active := by
  apply PqxdhRecordLiftFlat.support_keep_oracle (handler implementation)
    (fun current => current.2.position = before.2.position ∧ current.2.active = before.2.active) _ work before ⟨rfl, rfl⟩ result supported
  intro query current prior actual called
  have same := query_clock implementation query current actual called
  exact ⟨same.1.trans prior.1, same.2.trans prior.2⟩

/-- Each actual low callback advances the genuine source clock once; all of its root requests carry that same ordinal and command. -/
theorem low_clock
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : Low.Domain) (before : S × Trace S) (result : Low.Range query × (S × Trace S))
    (supported : result ∈ support ((low setup checks implementation query).run before)) :
    result.2.2.position = before.2.position + 1 ∧ result.2.2.active = some query :=
  program_clock implementation _ (before.1, enter query before.1 before.2) result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.root_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.root_record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.program_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.program_clock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_clock

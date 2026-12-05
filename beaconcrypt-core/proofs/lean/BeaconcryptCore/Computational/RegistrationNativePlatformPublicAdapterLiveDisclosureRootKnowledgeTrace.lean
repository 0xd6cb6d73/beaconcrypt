-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
/-! The public high interface has its own private chronological receipt tape. It records only its public operands and public reply, together with the actual source counts before and after that call. In particular, the low source tape's chosen Build operand, internal fresh-message coins and complete Finish application are never promoted to public facts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace
variable {source : RegistrationNativeMldsa.Source} {KemSK S A : Type}
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Spec (source := source) (KemSK := KemSK)

structure Receipt (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  opened : Nat
  closed : Nat
  entry : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Entry source KemSK

abbrev State (S : Type) (source : RegistrationNativeMldsa.Source) (KemSK : Type) := S × List (Receipt source KemSK)

noncomputable def handler (implementation : QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (clock : S → Nat) : QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT (State S source KemSK) ProbComp) :=
  fun query before => (fun result => (result.1, result.2, before.2 ++ [⟨clock before.1, clock result.2, ⟨query, result.1⟩⟩])) <$>
    (implementation query).run before.1

/-- Recording the public receipt makes no query or sampler call and preserves the literal same reply and complete source state. -/
theorem query_erase (implementation : QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (clock : S → Nat) (query : (Spec (source := source) (KemSK := KemSK)).Domain) (before : State S source KemSK) :
    Prod.map id Prod.fst <$> (handler implementation clock query).run before = (implementation query).run before.1 := by
  simp only [handler, StateT.run, Functor.map_map]
  exact id_map _

/-- Arbitrary adaptive high work has exactly the original source semantics after erasing only this public receipt tape. -/
theorem program_erase (implementation : QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (clock : S → Nat) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A) (before : State S source KemSK) :
    Prod.map id Prod.fst <$> (simulateQ (handler implementation clock) work).run before =
      (simulateQ implementation work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_erase implementation clock) work before

/-- Every appended item contains the literal public query and reply and the genuine pre/post source counts from the same callback. -/
theorem query_receipt (implementation : QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (clock : S → Nat) (query : (Spec (source := source) (KemSK := KemSK)).Domain) (before after : State S source KemSK)
    (reply : (Spec (source := source) (KemSK := KemSK)).Range query)
    (supported : (reply, after) ∈ support ((handler implementation clock query).run before)) :
    (reply, after.1) ∈ support ((implementation query).run before.1) ∧
      after.2 = before.2 ++ [⟨clock before.1, clock after.1, ⟨query, reply⟩⟩] := by
  simp only [handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact ⟨called, rfl⟩

/-- Later public observations retain all earlier exact public receipts, even when the source count does not advance. -/
theorem program_prefix (implementation : QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT S ProbComp))
    (clock : S → Nat) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State S source KemSK) (result : A × State S source KemSK)
    (supported : result ∈ support ((simulateQ (handler implementation clock) work).run before)) :
    ∃ suffix, result.2.2 = before.2 ++ suffix := by
  apply PqxdhRecordLiftFlat.support_keep_oracle (handler implementation clock)
    (fun current => ∃ suffix, current.2 = before.2 ++ suffix) _ work before ⟨[], (List.append_nil _).symm⟩ result supported
  intro query current prior actual called
  obtain ⟨suffix, prior⟩ := prior
  have receipt := (query_receipt implementation clock query current actual.2 actual.1 called).2
  exact ⟨suffix ++ [⟨clock current.1, clock actual.2.1, ⟨query, actual.1⟩⟩], by rw [receipt, prior, List.append_assoc]⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.query_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.query_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.program_prefix

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds

/-! Selected and known seal counters are stamped at the CTX query boundary. A separate sticky escape receipt wraps an entire adversary query and reads its entering and reached states, independent of the optional reply. Both instruments erase exactly on arbitrary full adaptive executions. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis
open AdaptiveCtxDynamicKnownKeys (Spec)

abbrev Counts := Nat × Nat

/-- Count actual selected seals and actual known-key seals in their distinct CTX classes. -/
def countStamp (query : Spec.Domain) (before : Counts) : Counts :=
  (before.1 + if AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal query then 1 else 0,
   before.2 + match query with
     | .inl _ => 0
     | .inr known => if AdaptiveCtxQueryBounds.SourceSeal known.request then 1 else 0)

/-- The same CTX implementation and full state, with query-class counters added after each real call. -/
noncomputable def countCtx {T : Type} (implementation : QueryImpl Spec (StateT T ProbComp)) :
    QueryImpl Spec (StateT (T × Counts) ProbComp) := fun query before =>
  (fun result => (result.1, (result.2, countStamp query before.2))) <$>
    (implementation query).run before.1

/-- A lowered coin belongs to neither seal class. -/
theorem countStamp_coin (coin : unifSpec.Domain) (before : Counts) :
    countStamp (.inl (.inl (.inl coin))) before = before := by
  simp [countStamp, AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal]

/-- Dropping counters retains the exact original one-query result and full reached state. -/
theorem count_query {T : Type} (implementation : QueryImpl Spec (StateT T ProbComp))
    (query : Spec.Domain) (before : T × Counts) :
    Prod.map id Prod.fst <$> (countCtx implementation query).run before =
      (implementation query).run before.1 := by
  simp only [countCtx, StateT.run, Functor.map_map, Prod.map, id_eq]
  exact id_map _

/-- Dropping counters retains the same complete adaptive execution, from any counter values. -/
theorem count_program {T A : Type} (implementation : QueryImpl Spec (StateT T ProbComp))
    (program : OracleComp Spec A) (before : T × Counts) :
    Prod.map id Prod.fst <$> (simulateQ (countCtx implementation) program).run before =
      (simulateQ implementation program).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (count_query implementation) program before

/-- Counted state and counters describe the actual same supported CTX call. -/
theorem count_result {T : Type} (implementation : QueryImpl Spec (StateT T ProbComp))
    (query : Spec.Domain) (before : T × Counts) (result : Spec.Range query × (T × Counts))
    (reached : result ∈ support ((countCtx implementation query).run before)) :
    (result.1, result.2.1) ∈ support ((implementation query).run before.1) ∧
      result.2.2 = countStamp query before.2 := by
  simp only [countCtx, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ⟨called, rfl⟩

/-- The first admitted query escapes if it reaches any known seal or an unpaired produced frame. -/
def escapeStep {ι T : Type} {spec : OracleSpec ι} (first : T → Bool)
    (trigger : spec.Domain → T → Bool) (known produced selected : T → Nat)
    (query : spec.Domain) (before after : T) : Bool :=
  first before && trigger query before &&
    (decide (known before < known after) ||
      (decide (produced before < produced after) && decide (selected after = selected before)))

/-- Stamp escape once around a full adversary call, retaining its real reply and reached state. -/
noncomputable def escapeHandler {ι T : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT T ProbComp))
    (mark : spec.Domain → T → T → Bool) : QueryImpl spec (StateT (T × Bool) ProbComp) :=
  fun query before =>
    (fun result => (result.1, (result.2, before.2 || mark query before.1 result.2))) <$>
      (implementation query).run before.1

/-- The escape instrument erases on one whole call, including failure and absent replies. -/
theorem escape_query {ι T : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT T ProbComp)) (mark : spec.Domain → T → T → Bool)
    (query : spec.Domain) (before : T × Bool) :
    Prod.map id Prod.fst <$> (escapeHandler implementation mark query).run before =
      (implementation query).run before.1 := by
  simp only [escapeHandler, StateT.run, Functor.map_map, Prod.map, id_eq]
  exact id_map _

/-- Erasing the escape bit preserves the entire original adaptive run from any entering flag. -/
theorem escape_program {ι T A : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT T ProbComp)) (mark : spec.Domain → T → T → Bool)
    (program : OracleComp spec A) (before : T × Bool) :
    Prod.map id Prod.fst <$> (simulateQ (escapeHandler implementation mark) program).run before =
      (simulateQ implementation program).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (escape_query implementation mark) program before

/-- The stamp is associated with the same actual call, without inspecting its reply shape. -/
theorem escape_result {ι T : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT T ProbComp)) (mark : spec.Domain → T → T → Bool)
    (query : spec.Domain) (before : T × Bool) (result : spec.Range query × (T × Bool))
    (reached : result ∈ support ((escapeHandler implementation mark query).run before)) :
    (result.1, result.2.1) ∈ support ((implementation query).run before.1) ∧
      result.2.2 = (before.2 || mark query before.1 result.2.1) := by
  simp only [escapeHandler, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ⟨called, rfl⟩

/-- An earlier escape remains set through any supported whole call. -/
theorem escape_absorbs {ι T : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT T ProbComp)) (mark : spec.Domain → T → T → Bool)
    (query : spec.Domain) (before : T × Bool) (already : before.2 = true)
    (result : spec.Range query × (T × Bool))
    (reached : result ∈ support ((escapeHandler implementation mark query).run before)) :
    result.2.2 = true := by
  rw [(escape_result implementation mark query before result reached).2, already, Bool.true_or]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.Counts' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.Counts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countCtx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countCtx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp_coin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_query' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_result' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeHandler' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_query' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_absorbs' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_absorbs

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp includes [Nat.add]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countCtx includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countStamp_coin excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.countCtx]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_program includes [OracleComp.map_run_simulateQ_eq_of_query_map_eq, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_query]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.count_result excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeHandler includes [Bool.or]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeHandler]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_program includes [OracleComp.map_run_simulateQ_eq_of_query_map_eq, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_query]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_absorbs includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.Counts excludes [simulateQ]

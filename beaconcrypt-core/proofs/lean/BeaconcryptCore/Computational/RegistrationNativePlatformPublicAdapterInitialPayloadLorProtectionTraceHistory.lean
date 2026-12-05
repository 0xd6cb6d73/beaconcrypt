-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordTargetPath
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! An executable erasable sidecar records the full input state, original query and reply, and full output state of each actual callback. Its execution witness keeps one exact adaptive history for subsequent before-success demand provenance. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory
open RegistrationNativeInterface (Entry FullSpec)
variable {S A : Type}
/-- One literal answered full-interface call and both complete source states. -/
structure Step (S : Type) where
  query : FullSpec.Domain
  reply : FullSpec.Range query
  before : S
  after : S
/-- Erase only state snapshots from a recorded callback. -/
def entry (step : Step S) : Entry := ⟨step.query, step.reply⟩
/-- Record an actual complete callback without inspecting or changing its result. -/
noncomputable def handler (implementation : QueryImpl FullSpec (StateT S ProbComp)) :
    QueryImpl FullSpec (StateT (S × List (Step S)) ProbComp) := fun query before =>
  (fun result => (result.1, (result.2, before.2 ++ [⟨query, result.1, before.1, result.2⟩]))) <$>
    (implementation query).run before.1
/-- Every stored snapshot belongs to its original supported chronological call. -/
inductive Executed (implementation : QueryImpl FullSpec (StateT S ProbComp)) : S → List (Step S) → S → Prop
  | nil (before : S) : Executed implementation before [] before
  | cons (step : Step S) (tail : List (Step S)) (after : S)
      (called : (step.reply, step.after) ∈ support ((implementation step.query).run step.before))
      (later : Executed implementation step.after tail after) :
      Executed implementation step.before (step :: tail) after
/-- Erasing one callback's metadata gives its literal original full result and state. -/
theorem query_erases (implementation : QueryImpl FullSpec (StateT S ProbComp)) (query : FullSpec.Domain)
    (before : S) (log : List (Step S)) :
    Prod.map id Prod.fst <$> (handler implementation query).run (before, log) =
      (implementation query).run before := by
  simp only [handler, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']

/-- Recording the entire adaptive callback history leaves its result and complete state unchanged. -/
theorem program_erases (implementation : QueryImpl FullSpec (StateT S ProbComp))
    (work : OracleComp FullSpec A) (before : S) (log : List (Step S)) :
    Prod.map id Prod.fst <$> (simulateQ (handler implementation) work).run (before, log) =
      (simulateQ implementation work).run before :=
  map_run_simulateQ_eq_of_query_map_eq (handler implementation) implementation Prod.fst
    (fun query current => query_erases implementation query current.1 current.2) work (before, log)

/-- Supported sidecar output contains the exact original callback execution, including its optional failures. -/
theorem program_executed (implementation : QueryImpl FullSpec (StateT S ProbComp))
    (work : OracleComp FullSpec A) (before : S) (log : List (Step S))
    (result : A × (S × List (Step S)))
    (supported : result ∈ support ((simulateQ (handler implementation) work).run (before, log))) :
    ∃ added, result.2.2 = log ++ added ∧ Executed implementation before added result.2.1 := by
  induction work using OracleComp.inductionOn generalizing before log result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨[], (List.append_nil log).symm, .nil before⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, current⟩, called, later⟩ := supported
    simp only [handler, StateT.run, support_map] at called
    obtain ⟨⟨returned, reached⟩, actual, equal⟩ := called
    cases equal
    obtain ⟨tail, appended, history⟩ := ih returned reached _ result later
    exact ⟨⟨query, returned, before, reached⟩ :: tail,
      by simpa only [List.append_assoc, List.singleton_append] using appended,
      .cons ⟨query, returned, before, reached⟩ tail result.2.1 actual history⟩

/-- Snapshot erasure gives the original chronological native-ledger path. -/
theorem executed_path (implementation : QueryImpl FullSpec (StateT S ProbComp))
    {before after : S} {steps : List (Step S)} (actual : Executed implementation before steps after) :
    RegistrationNativeSecretWordTargetPath.Path implementation before (steps.map entry) after := by
  induction actual with
  | nil current => exact .nil current
  | cons step tail current called later ih =>
    exact .cons step.query step.reply step.before step.after current (tail.map entry) called ih

#guard_full_output_values program_erases includes [query_erases]
#guard_full_output_values program_executed includes [Executed.cons]
#guard_full_output_values executed_path includes [RegistrationNativeSecretWordTargetPath.Path.cons]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.Step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.entry' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.Executed' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.Executed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.query_erases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_executed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_executed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.executed_path' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.executed_path

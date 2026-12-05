-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked
/-! The literal private-marker production compiler has zero legacy secrecy calls on all replies. Ordinary calls, public refusals and both trusted Build markers retain their exact source query order. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Native Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient (Spec forward)
variable {A : Type}

def IsSecrecy : Spec.Domain → Prop
  | .inl query => query.isRight
  | .inr _ => False

instance : DecidablePred IsSecrecy := fun request => match request with
  | .inl query => inferInstanceAs (Decidable (query.isRight = true))
  | .inr _ => isFalse id

/-- Forwarding a native core-only source program through the literal private marker interface does not create a legacy secrecy call. -/
theorem forward_source (work : OracleComp Native A)
    (bounded : work.IsQueryBoundP (fun query => query.isRight) 0) :
    (simulateQ forward work).IsQueryBoundP IsSecrecy 0 := by
  apply RawCtxSourceOpen.simulate_bound forward (fun query => query.isRight) _ _ 0 bounded
  intro query
  cases query with
  | inl core => simp only [forward, IsSecrecy, Sum.isRight_inl, Bool.false_eq_true, ite_false,
      isQueryBoundP_query_iff, false_implies]
  | inr secrecy =>
    simp only [forward, IsSecrecy, Sum.isRight_inr, ite_true,
      isQueryBoundP_query_iff, true_implies]
    decide

/-- Both actual admitted Build markers and every refused challenge contain zero legacy secrecy requests. -/
theorem challenge_source (bit : Bool) (session : Nat) (left right : Slice U8) (before : Monitor) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run before).IsQueryBoundP IsSecrecy 0 := by
  by_cases admitted : !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_left admitted,
      forward, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery, IsSecrecy,
      Sum.isRight_inl, Bool.false_eq_true, isQueryBoundP_query_bind_iff, isQueryBoundP_pure,
      not_false_eq_true, true_or, true_and, forall_true_iff]
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_right admitted,
      isQueryBoundP_pure]

/-- The actual production marked callback never reaches the legacy secrecy branch, for all native replies and all monitor histories. -/
theorem query_source (bit : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain) (before : Monitor) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit query).run before).IsQueryBoundP IsSecrecy 0 := by
  rcases query with ordinary | ⟨session, left, right⟩
  · exact forward_source _
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.ordinary_no_secrecy ordinary before)
  · exact challenge_source bit session left right before

/-- The complete actual private-marker AST has zero legacy secrecy requests while retaining both challenge markers and every private application result. -/
theorem program_source (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : Monitor) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work before).IsQueryBoundP IsSecrecy 0 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile, simulateQ_pure, StateT.run_pure,
      isQueryBoundP_pure]
  | query_bind query next ih =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind]
    exact isQueryBoundP_bind (query_source bit query before) (fun result _reached => ih result.1 result.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.forward_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.forward_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.challenge_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.challenge_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.program_source

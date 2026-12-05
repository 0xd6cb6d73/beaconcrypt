-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
/-! The actual complete G2 native observer projects exactly to its material-demand classifier, forwarding all source calls and preserving each reply. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand (nativeDemands)
variable {n : Nat} {KemSK X : Type}
def demandEvent : (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) →
    (RegistrationNativePublicFrontend.Spec n KemSK).Range query → Option Message
  | .inl (.inr (.inl (.inl message))), _ => some message
  | _, _ => none
private def eventDemand : RegistrationNativeG2Trace.Event → Option Message
  | .demand message => some message
  | _ => none
private theorem demands_eq (before : RegistrationNativeG2Trace.State) :
    nativeDemands before = before.events.filterMap eventDemand := rfl
private theorem attempt_demands (role : PqxdhRecordLiftInterface.Role) (before : RegistrationNativeG2Trace.State) :
    nativeDemands (RegistrationNativeG2Trace.attempt role before) = nativeDemands before := by
  cases current : before.current <;> simp [RegistrationNativeG2Trace.attempt, current, demands_eq, eventDemand]
private theorem installed_demands (role : PqxdhRecordLiftInterface.Role) (reply : Bool) (before : RegistrationNativeG2Trace.State) :
    nativeDemands (RegistrationNativeG2Trace.installed role reply before) = nativeDemands before := by
  cases reply <;> cases current : before.current <;> simp [RegistrationNativeG2Trace.installed, current, demands_eq, eventDemand]
private theorem step_project (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain)
    (reply : (RegistrationNativePublicFrontend.Spec n KemSK).Range query) (before : RegistrationNativeG2Trace.State) :
    nativeDemands (RegistrationNativeG2Trace.finish query reply (RegistrationNativeG2Trace.begin query before)) =
      nativeDemands before ++ (demandEvent query reply).toList := by
  rcases query with (message | (message | common) | kem) | record
  · simp [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, demands_eq, eventDemand]
  · simp [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, demands_eq, eventDemand]
  · rcases common with publication | coin | capability
    · simp only [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, Option.toList_none, List.append_nil]
    · simp only [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, Option.toList_none, List.append_nil]
    · cases capability <;> simp only [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish,
        demandEvent, installed_demands, attempt_demands, Option.toList_none, List.append_nil]
  · rcases kem with (other | key) | (pool | key)
    · simp only [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, Option.toList_none, List.append_nil]
    · simp [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, demands_eq, eventDemand]
    · cases pool <;> simp only [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, Option.toList_none, List.append_nil]
    · simp [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, demands_eq, eventDemand]
  · simp only [RegistrationNativeG2Trace.begin, RegistrationNativeG2Trace.finish, demandEvent, Option.toList_none, List.append_nil]
/-- Each original native query has exactly the demand observation retained by the existing full G2 observer. -/
theorem query_project (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) (before : RegistrationNativeG2Trace.State) :
    Prod.map id nativeDemands <$> (RegistrationNativeG2Trace.handler query).run before =
      (traceImpl demandEvent query).run (nativeDemands before) := by
  simp only [RegistrationNativeG2Trace.handler, traceImpl, StateT.run, Functor.map_map,
    bind_pure_comp, Prod.map_def, id_eq, step_project]

/-- Exact projection of the full G2 observer on every adaptive native query tree, preserving all source calls and replies. -/
theorem program_project (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) X) (before : RegistrationNativeG2Trace.State) :
    Prod.map id nativeDemands <$> (simulateQ RegistrationNativeG2Trace.handler work).run before =
      (simulateQ (traceImpl demandEvent) work).run (nativeDemands before) :=
  map_run_simulateQ_eq_of_query_map_eq RegistrationNativeG2Trace.handler (traceImpl demandEvent) nativeDemands query_project work before

def buildEmbedding : QueryImpl (RegistrationNativePlatformServerFrontendCompiler.Spec n) (OracleComp (RegistrationNativePublicFrontend.Spec n KemSK)) :=
  RegistrationNativePlatformPublicCoinEmbedding.embed ∘ₛ RegistrationNativePlatformPublicFrontend.embedLocal ∘ₛ RegistrationNativePlatformPublicFrontend.buildEmbedding

/-- The actual Build native embedding forwards exactly its one material-demand message at each demand leaf. -/
theorem embedding_query (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain) (log : List Message) :
    simulateQ (buildEmbedding (KemSK := KemSK))
      ((traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n)) query).run log) =
    (simulateQ (traceImpl demandEvent) (buildEmbedding query)).run log := by
  rcases query with message | effect | coin
  all_goals
    simp only [buildEmbedding, QueryImpl.compose, RegistrationNativePlatformPublicFrontend.buildEmbedding,
      RegistrationNativePlatformPublicFrontend.localQuery, RegistrationNativePlatformPublicFrontend.effect,
      RegistrationNativePlatformPublicFrontend.localCoin, RegistrationNativePlatformPublicFrontend.embedLocal,
      RegistrationNativePlatformPublicFrontend.publicCoin, RegistrationNativePlatformPublicCoinEmbedding.embed,
      RegistrationNativePublicFrontend.effect, RegistrationNativePublicFrontend.liftLocal,
      traceImpl, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand,
      demandEvent, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run]
  all_goals rfl

/-- The real native Build embedding preserves the entire adaptive demand log and every answered source query. -/
theorem embedding_program (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X) (log : List Message) :
    simulateQ (buildEmbedding (KemSK := KemSK))
      ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n))) work).run log) =
    (simulateQ (traceImpl demandEvent) (simulateQ buildEmbedding work)).run log := by
  have dictionaries : (buildEmbedding (n := n) (KemSK := KemSK)).mapStateTBase
      (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n))) =
      traceImpl demandEvent ∘ₛ buildEmbedding := by
    funext query before
    exact embedding_query query before
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries, QueryImpl.simulateQ_compose]

/-- The full actual G2 native observer on a Build compiler tree has exactly the real SDK compiler's material-demand sequence. -/
theorem embedding_project (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X) :
    Prod.map id nativeDemands <$>
      (simulateQ RegistrationNativeG2Trace.handler (simulateQ (buildEmbedding (KemSK := KemSK)) work)).run RegistrationNativeG2Trace.initial =
    simulateQ buildEmbedding
      ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n))) work).run []) := by
  have projected := program_project (simulateQ (buildEmbedding (KemSK := KemSK)) work) RegistrationNativeG2Trace.initial
  change _ = (simulateQ (traceImpl demandEvent) (simulateQ buildEmbedding work)).run [] at projected
  exact projected.trans (embedding_program work []).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.demandEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.demandEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.query_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.query_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.program_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.program_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.buildEmbedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.buildEmbedding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.embedding_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.embedding_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.embedding_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.embedding_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.embedding_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.embedding_project

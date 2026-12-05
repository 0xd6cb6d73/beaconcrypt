-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend
/-! The actual frontend embedding preserves each material-demand message and the full demand/seal observer projects to that same sequence. This is a same-query source correspondence, retaining every reply and failure continuation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent sealOf)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontend (Spec server)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace (stageDemand)
variable {n : Nat} {KemSK X : Type}

def eventMessage : Event n → Option Message
  | .demand message _ => some message
  | .seal _ => none

def frontDemand : (query : (Spec n KemSK).Domain) → (Spec n KemSK).Range query → Option Message
  | .inl (.inr message), _ => some message
  | _, _ => none

/-- Forgetting only the reply/seal payloads retains exactly the actual frontend demand classifier. -/
theorem classifier (query : (Spec n KemSK).Domain) (reply : (Spec n KemSK).Range query) :
    (frontEvent query reply).bind eventMessage = frontDemand query reply := by
  rcases query with (other | message) | world | ctx
  · rfl
  · rfl
  · rfl
  · change ((sealOf ctx).map Event.seal).bind eventMessage = none
    cases sealOf ctx <;> rfl

/-- Each literal Server embedding forwards the same answered demand query and its observer message. -/
theorem server_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain) (log : List Message) :
    simulateQ (server (KemSK := KemSK)) ((traceImpl stageDemand query).run log) =
      (simulateQ (traceImpl frontDemand) (server query)).run log := by
  rcases query with message | effect | ctx
  all_goals
    simp only [server, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.ctx, PqxdhRecordLiftInterface.effectLift,
      traceImpl, stageDemand, frontDemand, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run]
  all_goals rfl

/-- The actual Server frontend embedding preserves the complete adaptive demand observation and every source query. -/
theorem server_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) X) (log : List Message) :
    simulateQ (server (KemSK := KemSK)) ((simulateQ (traceImpl stageDemand) work).run log) =
      (simulateQ (traceImpl frontDemand) (simulateQ server work)).run log := by
  have dictionaries :
      (server (n := n) (KemSK := KemSK)).mapStateTBase (traceImpl stageDemand) =
        traceImpl frontDemand ∘ₛ server := by
    funext query before
    exact server_query query before
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries, QueryImpl.simulateQ_compose]

def project (log : List (Event n)) : List Message := log.filterMap eventMessage

private theorem step_project (query : (Spec n KemSK).Domain) (reply : (Spec n KemSK).Range query) (log : List (Event n)) :
    project (log ++ (frontEvent query reply).toList) = project log ++ (frontDemand query reply).toList := by
  simp only [project, List.filterMap_eq_flatMap_toList, List.flatMap_append]
  rw [← classifier query reply]
  simp only [Option.toList_bind, Function.comp_def]

/-- One answered query has the same material-demand observation in the full demand/seal log and its exact projection. -/
theorem query_project (query : (Spec n KemSK).Domain) (log : List (Event n)) :
    Prod.map id project <$> (traceImpl frontEvent query).run log =
      (traceImpl frontDemand query).run (project log) := by
  simp only [traceImpl, StateT.run, map_bind, map_pure, Prod.map_def, id_eq, step_project]

/-- The complete actual demand/seal observer projects to the same adaptive demand sequence without changing any source reply or result. -/
theorem program_project (work : OracleComp (Spec n KemSK) X) (log : List (Event n)) :
    Prod.map id project <$> (simulateQ (traceImpl frontEvent) work).run log =
      (simulateQ (traceImpl frontDemand) work).run (project log) :=
  map_run_simulateQ_eq_of_query_map_eq (traceImpl frontEvent) (traceImpl frontDemand) project query_project work log

/-- The existing full frontend nonce observer has exactly the actual Server compiler's demand messages, in the same order and with every reply retained. -/
theorem server_project (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) X) :
    Prod.map id project <$>
      (simulateQ (traceImpl frontEvent) (simulateQ (server (KemSK := KemSK)) work)).run [] =
      simulateQ server ((simulateQ (traceImpl stageDemand) work).run []) := by
  have projected := program_project (simulateQ (server (KemSK := KemSK)) work) []
  change Prod.map id project <$>
    (simulateQ (traceImpl frontEvent) (simulateQ (server (KemSK := KemSK)) work)).run [] =
    (simulateQ (traceImpl frontDemand) (simulateQ server work)).run [] at projected
  exact projected.trans (server_program work []).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.eventMessage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.eventMessage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.frontDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.frontDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.classifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.classifier

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.server_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.server_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.server_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.server_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.query_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.query_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.program_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.program_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.server_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.server_project

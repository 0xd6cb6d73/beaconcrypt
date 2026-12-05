-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection
/-! The actual native frontend demand observer preserves the distinct public coin source while transporting Build compiler demand logs through the literal platform embeddings. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection (demandEvent)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand (nativeDemands)
variable {n : Nat} {KemSK X : Type}
def platformDemand : (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain) →
    (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Range query → Option Message
  | .inl query, reply => demandEvent query reply
  | .inr _, _ => none

/-- Actual public-coin embedding changes no material-demand observation or adaptive query reply. -/
theorem coin_query (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain) (log : List Message) :
    simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((traceImpl platformDemand query).run log) =
    (simulateQ (traceImpl demandEvent) (RegistrationNativePlatformPublicCoinEmbedding.embed query)).run log := by
  rcases query with query | coin
  all_goals
    simp only [platformDemand, RegistrationNativePlatformPublicCoinEmbedding.embed, RegistrationNativePublicFrontend.effect,
      RegistrationNativePublicFrontend.liftLocal, traceImpl, demandEvent, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, StateT.run]
  all_goals rfl

/-- The same concrete public coin embedding preserves the entire demand observation on arbitrary adaptive native programs. -/
theorem coin_program (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) X) (log : List Message) :
    simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((simulateQ (traceImpl platformDemand) work).run log) =
    (simulateQ (traceImpl demandEvent) (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed work)).run log := by
  have dictionaries : RegistrationNativePlatformPublicCoinEmbedding.embed.mapStateTBase (traceImpl (platformDemand (n := n) (KemSK := KemSK))) =
      traceImpl demandEvent ∘ₛ RegistrationNativePlatformPublicCoinEmbedding.embed := by
    funext query before
    exact coin_query query before
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries, QueryImpl.simulateQ_compose]

/-- Projecting the actual native G2 block observer recovers the same literal platform callback demand log, with coins still in their original source positions. -/
theorem coin_project (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) X) :
    Prod.map id nativeDemands <$>
      (simulateQ RegistrationNativeG2Trace.handler (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed work)).run RegistrationNativeG2Trace.initial =
    simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((simulateQ (traceImpl platformDemand) work).run []) := by
  have projected := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection.program_project
    (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed work) RegistrationNativeG2Trace.initial
  change _ = (simulateQ (traceImpl demandEvent) (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed work)).run [] at projected
  exact projected.trans (coin_program work []).symm

def serverEmbedding : QueryImpl (RegistrationNativePlatformServerFrontendCompiler.Spec n) (OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK)) :=
  RegistrationNativePlatformPublicFrontend.embedLocal ∘ₛ RegistrationNativePlatformPublicFrontend.buildEmbedding

/-- Every actual Build embedding leaf preserves exactly its material-demand message. -/
theorem server_query (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain) (log : List Message) :
    simulateQ (serverEmbedding (KemSK := KemSK))
      ((traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n)) query).run log) =
    (simulateQ (traceImpl platformDemand) (serverEmbedding query)).run log := by
  rcases query with message | effect | coin
  all_goals
    simp only [serverEmbedding, QueryImpl.compose, RegistrationNativePlatformPublicFrontend.buildEmbedding,
      RegistrationNativePlatformPublicFrontend.localQuery, RegistrationNativePlatformPublicFrontend.effect,
      RegistrationNativePlatformPublicFrontend.localCoin, RegistrationNativePlatformPublicFrontend.embedLocal,
      RegistrationNativePlatformPublicFrontend.publicCoin, platformDemand, demandEvent,
      traceImpl, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run]
  all_goals rfl

theorem server_program (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X) (log : List Message) :
    simulateQ (serverEmbedding (KemSK := KemSK))
      ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n))) work).run log) =
    (simulateQ (traceImpl platformDemand) (simulateQ serverEmbedding work)).run log := by
  have dictionaries : (serverEmbedding (n := n) (KemSK := KemSK)).mapStateTBase
      (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n))) =
      traceImpl platformDemand ∘ₛ serverEmbedding := by
    funext query before
    exact server_query query before
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries, QueryImpl.simulateQ_compose]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.platformDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.platformDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.coin_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.coin_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.coin_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.coin_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.coin_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.coin_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.serverEmbedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.serverEmbedding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.server_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.server_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.server_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.server_program

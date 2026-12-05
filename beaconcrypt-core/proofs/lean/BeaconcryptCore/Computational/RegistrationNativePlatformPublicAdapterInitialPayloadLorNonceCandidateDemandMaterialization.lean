-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection
import BeaconcryptCore.Computational.RegistrationNativePlatformMaterializedFrontend
/-! The actual demand-only observer commutes with private seed materialization. It records the unchanged actual request and leaves translated replies, installations, failures and source order intact. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeDemandProjection (demandEvent)
open RegistrationNativeG3MaterializedLocal (translate)
open RegistrationNativeG3AuditedWorld (Seeds)
variable {n : Nat} {KemSK X : Type}

/-- Private seed materialization preserves the actual demand request of every query. -/
theorem query_source (full : Bool) (seeds : Seeds n)
    (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) (log : List Message) :
    simulateQ (translate full seeds) ((traceImpl demandEvent query).run log) =
    (simulateQ (traceImpl demandEvent) (translate full seeds query)).run log := by
  cases full <;> rcases query with (message | (message | (publication | coin | capability)) | kem) | record
  all_goals try cases capability
  all_goals try casesm* PqxdhRecordLiftInterface.KernelRef _
  all_goals simp only [translate, traceImpl, demandEvent, StateT.run, simulateQ_spec_query,
    Bool.false_eq_true, ite_true, ite_false, simulateQ_map, Functor.map_map, bind_pure_comp]
  all_goals rfl

/-- Every adaptive native tree keeps exactly the same demand sublog through seed materialization, with every translated reply and continuation retained. -/
theorem program_source (full : Bool) (seeds : Seeds n)
    (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) X) (log : List Message) :
    simulateQ (translate full seeds) ((simulateQ (traceImpl demandEvent) work).run log) =
    (simulateQ (traceImpl demandEvent) (simulateQ (translate full seeds) work)).run log := by
  have dictionaries : (translate (KemSK := KemSK) full seeds).mapStateTBase (traceImpl demandEvent) =
      traceImpl demandEvent ∘ₛ translate full seeds := by
    funext query before
    exact query_source full seeds query before
  rw [QueryImpl.simulateQ_mapStateTBase_run, dictionaries, QueryImpl.simulateQ_compose]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandMaterialization.program_source

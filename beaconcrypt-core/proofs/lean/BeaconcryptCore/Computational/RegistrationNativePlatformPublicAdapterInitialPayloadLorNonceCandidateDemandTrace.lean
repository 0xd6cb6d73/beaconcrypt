-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace
import BeaconcryptCore.Computational.RegistrationNativeSecretWordFrontendTrace
/-! The demand-only logger is an exact order-preserving projection of the existing chronological Word observer, retaining demand multiplicity and the full original result. The actual current Build-to-Word embedding carries the moved-token atom allowance unchanged; every supported per-Build demand trace therefore inherits that allowance. All source failures and effects remain in their original query tree. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWordFrontendTrace (Event State begin finish)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
variable {n : Nat} {KemSK A : Type}
private def eventDemand : Event → Option Message
  | .demand message => some message
  | _ => none

def demands (before : State) : List Message := before.events.filterMap eventDemand

def demandEvent : (query : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain) →
    (RegistrationNativeSecretWordInterface.Spec n KemSK).Range query → Option Message
  | .inl (.inr (.inl (.inl message))), _ => some message
  | _, _ => none

private theorem attempt_demands (role : PqxdhRecordLiftInterface.Role) (before : State) :
    demands (RegistrationNativeSecretWordFrontendTrace.attempt role before) = demands before := by
  cases current : before.current with
  | none => simp only [RegistrationNativeSecretWordFrontendTrace.attempt, current]
  | some message => simp only [RegistrationNativeSecretWordFrontendTrace.attempt, current, demands,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil, eventDemand, List.append_nil]
private theorem installed_demands (role : PqxdhRecordLiftInterface.Role) (reply : Bool) (before : State) :
    demands (RegistrationNativeSecretWordFrontendTrace.installed role reply before) = demands before := by
  cases reply <;> cases current : before.current <;>
    simp only [RegistrationNativeSecretWordFrontendTrace.installed, current, demands,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil, eventDemand, List.append_nil]

theorem step_demands (query : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain)
    (reply : (RegistrationNativeSecretWordInterface.Spec n KemSK).Range query) (before : State) :
    demands (finish query reply (begin query before)) = demands before ++ (demandEvent query reply).toList := by
  rcases query with (prepare | (demand | (publication | environment)) | ((other | key) | (pool | key))) | record
  case inl.inr.inl.inr.inr =>
    cases environment with
    | inl coin => simp only [begin, finish, demandEvent, Option.toList_none, List.append_nil]
    | inr capability =>
      cases capability <;> simp only [begin, finish, demandEvent, Option.toList_none, List.append_nil]
      all_goals exact (installed_demands _ _ _).trans (attempt_demands _ _)
  all_goals simp only [begin, finish, demandEvent, demands, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, eventDemand, Option.toList_some, Option.toList_none, List.append_nil]
/-- The demand-only logger is the exact order-preserving projection of the existing chronological source observer. -/
theorem query_source (query : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain) (before : State) :
    Prod.map id demands <$> (RegistrationNativeSecretWordFrontendTrace.handler query).run before =
      (traceImpl demandEvent query).run (demands before) := by
  simp only [RegistrationNativeSecretWordFrontendTrace.handler, traceImpl, StateT.run, bind_pure_comp, Functor.map_map]
  congr 1
  funext reply
  exact Prod.ext rfl (step_demands query reply before)
/-- The same projection preserves every adaptive program and its complete original result. -/
theorem program_source (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) A) (before : State) :
    Prod.map id demands <$> (simulateQ RegistrationNativeSecretWordFrontendTrace.handler work).run before =
      (simulateQ (traceImpl demandEvent) work).run (demands before) :=
  map_run_simulateQ_eq_of_query_map_eq RegistrationNativeSecretWordFrontendTrace.handler (traceImpl demandEvent)
    demands query_source work before
/-- A demand witness in the projection is exactly a demand event in the original observer. -/
theorem mem_demands (message : Message) (before : State) :
    message ∈ demands before ↔ Event.demand message ∈ before.events := by
  constructor
  · intro member
    obtain ⟨event, present, selected⟩ := List.mem_filterMap.mp member
    cases event <;> simp only [eventDemand, reduceCtorEq, Option.some.injEq] at selected
    cases selected
    exact present
  · intro member
    exact List.mem_filterMap.mpr ⟨Event.demand message, member, rfl⟩
/-- A symbolic query directly asks for material under the selected opaque atom. -/
def IsAtomDemand : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain → Prop
  | .inl (.inr (.inl (.inl message))) => message.kem = RegistrationNativeSecretWord.Word.atom
  | _ => False
private noncomputable instance atomDecidable : DecidablePred (IsAtomDemand (n := n) (KemSK := KemSK)) := fun query => by
  classical
  exact inferInstance

/-- The exact current source embedding preserves the atom-demand bill without adding a query. -/
theorem embedding_bound (work : OracleComp (RegistrationNativePlatformSecretWordBuild.Spec n) A) (cap : Nat)
    (bounded : work.IsQueryBoundP RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.IsAtomDemand cap) :
    (simulateQ (RegistrationNativeSecretWordInterface.liftLocal false ∘ₛ
      RegistrationNativePlatformSecretWordBuild.wordEmbedding (KemSK := KemSK)) work).IsQueryBoundP (IsAtomDemand (KemSK := KemSK)) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ _ _ bounded
  intro query
  rcases query with message | environment | coin
  all_goals simp [QueryImpl.apply_compose, RegistrationNativePlatformSecretWordBuild.wordEmbedding,
    RegistrationNativeSecretWordInterface.liftLocal, RegistrationNativeSecretWordInterface.demand,
    RegistrationNativeSecretWordInterface.effect, IsAtomDemand,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.IsAtomDemand, isQueryBoundP_query_iff]
  intro atomic
  simp only [atomic, ite_true, Nat.zero_lt_one]
/-- Every actual supported demand log inherits the opaque-atom query allowance, with occurrence multiplicity retained. -/
theorem trace_atom_count (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) A) (cap : Nat)
    (bounded : work.IsQueryBoundP (IsAtomDemand (KemSK := KemSK)) cap) (result : A × List Message)
    (member : result ∈ RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.Traces demandEvent work) :
    result.2.countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) ≤ cap := by
  apply RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.count_le demandEvent (IsAtomDemand (KemSK := KemSK))
    (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) ?_ cap work bounded result member
  intro query reply message event atomic
  rcases query with (prepare | (demand | (publication | environment)) | ((other | key) | (pool | key))) | record
  all_goals simp only [demandEvent, reduceCtorEq, Option.some.injEq] at event
  cases event
  change message.kem = RegistrationNativeSecretWord.Word.atom
  exact of_decide_eq_true atomic
section Actual
variable {I Platform E : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (sign : beaconcrypt_core.registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : beaconcrypt_core.commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (reserve : StateT Platform ProbComp Bool)
/-- The actual corrected typed Build's entire Word query tree inherits exactly its own moved token's atom allowance. -/
theorem build_bound (handle : Nat) (application : Option (Aeneas.Std.Slice Aeneas.Std.U8))
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform) :
    ((RegistrationNativePlatformSecretWordFrontend.build (n := n) setup sign view failure allocation erased helper writer reserve
      handle application source).run before).IsQueryBoundP (IsAtomDemand (KemSK := KemSK))
      (RegistrationNativeSecretWordAtomSessionCredit.weight (RegistrationNativeSecretWordServerMaterial.take handle before.1.server).1) := by
  simp only [RegistrationNativePlatformSecretWordFrontend.build, StateT.run, isQueryBoundP_map_iff]
  exact embedding_bound _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildDemand.body_atom_bound
      setup.source view failure allocation erased helper sign writer reserve handle application before.1.server
      (before.1.environment.receipts, before.2))
end Actual
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.demands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.demands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.demandEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.demandEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.step_demands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.step_demands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.mem_demands' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.mem_demands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.IsAtomDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.IsAtomDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.embedding_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.embedding_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.trace_atom_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.trace_atom_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.build_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.build_bound

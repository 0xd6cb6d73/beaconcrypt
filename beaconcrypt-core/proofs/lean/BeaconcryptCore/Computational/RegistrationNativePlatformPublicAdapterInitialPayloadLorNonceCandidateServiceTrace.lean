-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog
/-! The actual masked five-leaf SDK compiler emits exactly the material demand named by each reached service request; its AD hash, pin, reservation and occupancy leaves emit none. These observer equations preserve all source results and failures. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageServer (Spec stage liftStage retain)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog (serviceEvent requestLog)
variable {n : Nat} {X : Type}
def stageDemand : (query : (Spec n).Domain) → (Spec n).Range query → Option Message
  | .inl message, _ => some message
  | .inr _, _ => none

private theorem stage_silent (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) (log : List Message) :
    (simulateQ (traceImpl stageDemand) (simulateQ stage work)).run log =
      (fun result => (result, log)) <$> simulateQ stage work := by
  let : MonadLift (OracleComp (Spec n)) (StateT (List Message) (OracleComp (Spec n))) := ⟨StateT.lift⟩
  rw [← QueryImpl.simulateQ_compose]
  have same : traceImpl (stageDemand (n := n)) ∘ₛ stage =
      (stage (n := n)).liftTarget (StateT (List Message) (OracleComp (Spec n))) := by
    funext query before
    simp only [QueryImpl.compose, stage, simulateQ_spec_query, traceImpl, stageDemand, Option.toList_none,
      List.append_nil, QueryImpl.liftTarget_apply]
    rfl
  rw [same, simulateQ_liftTarget]
  change (do let result ← simulateQ stage work; pure (result, log)) = _
  exact bind_pure_comp _ _

variable {P E : Type} [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

omit primitive in
private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
omit primitive in
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun answer => (answer, before)) <$> work := bind_pure_comp _ _
omit primitive in
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
omit primitive in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : A → B) (work : StateT S m A) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _
local notation "compiler" => RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n)
  source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder

private theorem stage_service (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : Message) (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) (log : List Message) :
    (simulateQ (traceImpl stageDemand) ((compiler (.service control initial message)).run before)).run log =
      (fun result => (result, log ++ [message])) <$> (compiler (.service control initial message)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run, bind_apply, lift_apply,
    simulateQ_bind, simulateQ_spec_query, traceImpl, stageDemand, bind_map_left, map_bind]
  simp only [bind_assoc, pure_bind, Option.toList_some]
  apply bind_congr
  intro choice
  cases choice with
  | none => simp only [pure_apply, simulateQ_pure, map_pure]
  | some choice => exact stage_silent _ _


/-- Every actual masked SDK leaf emits exactly the demand of its service request and no other material demand. -/
theorem stage_query (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) (log : List Message) :
    (simulateQ (traceImpl stageDemand) ((compiler query).run before)).run log =
      (fun result => (result, log ++ (serviceEvent query result.1).toList)) <$> (compiler query).run before := by
  cases query with
  | service control initial message =>
    simpa only [serviceEvent, Option.toList_some] using stage_service source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder control initial message before log
  | adHash pending =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, liftStage, StateT.run, serviceEvent,
      Option.toList_none, List.append_nil, OracleSpec.Range, RegistrationNativePlatformServerFrontendProgram.Spec, RegistrationNativePlatformServerFrontendProgram.Reply] using
      stage_silent (n := n) ((retain (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (RegistrationNativePlatformServerRestrictedService.adHash pending))).run before) log
  | pin current =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, liftStage, StateT.run, serviceEvent,
      Option.toList_none, List.append_nil, OracleSpec.Range, RegistrationNativePlatformServerFrontendProgram.Spec, RegistrationNativePlatformServerFrontendProgram.Reply] using
      stage_silent (n := n) ((retain (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (RegistrationNativePlatformServerRestrictedService.pin current))).run before) log
  | reserve =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, liftStage, StateT.run, serviceEvent,
      Option.toList_none, List.append_nil, OracleSpec.Range, RegistrationNativePlatformServerFrontendProgram.Spec, RegistrationNativePlatformServerFrontendProgram.Reply] using
      stage_silent (n := n) ((retain (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (RegistrationNativePlatformBoundCompiler.liftPlatform (RegistrationNativePlatformEffectCompiler.compile reserve)))).run before) log
  | present keyId =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run, lift_apply, simulateQ_map,
      simulateQ_spec_query, map_apply, traceImpl, stageDemand, serviceEvent, Option.toList_none, List.append_nil,
      bind_pure_comp, Functor.map_map]
    rfl

private theorem stage_dictionary :
    ((traceImpl (stageDemand (n := n))).mapStateTBase compiler).flattenStateT =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler := by
  funext query before
  rcases before with ⟨current, log⟩
  change (((traceImpl (stageDemand (n := n))).mapStateTBase compiler).flattenStateT query).run (current, log) =
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler query).run (current, log)
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run,
    stage_query source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder query current log]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged, StateT.run, Functor.map_map]

/-- The same actual demand sequence is retained through every adaptive SDK continuation, with all source state and failures. -/
theorem stage_program (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) (log : List Message) :
    (simulateQ (traceImpl stageDemand) ((simulateQ compiler work).run before)).run log =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler) work).run (before, log) := by
  have actual := simulateQ_mapStateTBase_run_eq_map_flattenStateT (traceImpl (stageDemand (n := n))) compiler work before log
  rw [stage_dictionary source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder] at actual
  exact actual

private theorem request_query (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : (RegistrationNativePlatformBoundCompiler.PublicState P × Bool) × List Message) :
    Prod.map id Prod.swap <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler query).run before =
    (((compiler).mapStateTBase (traceImpl serviceEvent)).flattenStateT query).run before.swap := by
  rcases before with ⟨current, log⟩
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged, traceImpl, StateT.run,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, Prod.swap, id_eq]

private theorem request_program (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) (log : List Message) :
    (simulateQ compiler ((simulateQ (traceImpl serviceEvent) work).run log)).run before =
      (fun result => ((result.1, result.2.2), result.2.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler) work).run (before, log) := by
  have projected := map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler)
    ((compiler).mapStateTBase (traceImpl serviceEvent)).flattenStateT Prod.swap
    (request_query source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder) work (before, log)
  have natural := simulateQ_mapStateTBase_run_eq_map_flattenStateT compiler (traceImpl serviceEvent) work log before
  simp only [Prod.swap] at projected
  rw [← projected] at natural
  simpa only [Functor.map_map, Prod.map_def, Prod.swap, id_eq] using natural

/-- The actual masked material-demand observer equals the executable same-run SDK request logger, preserving every source result and complete poststate. -/
theorem stage_source (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) :
    (simulateQ (traceImpl stageDemand) ((simulateQ compiler work).run before)).run [] =
      (fun result => ((result.1.1, result.2), result.1.2)) <$>
        (simulateQ compiler (requestLog work)).run before := by
  have actual := stage_program (n := n) source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder work before []
  have requested := congrArg (Functor.map
    (fun result : (X × List Message) × (RegistrationNativePlatformBoundCompiler.PublicState P × Bool) => ((result.1.1, result.2), result.1.2)))
    (request_program (n := n) source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder work before [])
  simp only [Functor.map_map] at requested
  exact actual.trans requested.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stageDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stageDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stage_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stage_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stage_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stage_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stage_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stage_source

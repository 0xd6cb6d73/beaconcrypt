-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog
/-! Exact native five-leaf SDK material-demand observation. Every reached service request emits its actual demanded descriptor; all four other source leaves are demand-free, with failures and poststates preserved. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformServerFrontendCompiler (Spec embed liftEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog (serviceEvent requestLog)
variable {n : Nat} {X : Type}
def nativeDemand : (query : (Spec n).Domain) → (Spec n).Range query → Option Message
  | .inl message, _ => some message
  | .inr _, _ => none

private theorem effects_silent (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) X) (log : List Message) :
    (simulateQ (traceImpl nativeDemand) (simulateQ embed work)).run log =
      (fun result => (result, log)) <$> simulateQ embed work := by
  let : MonadLift (OracleComp (Spec n)) (StateT (List Message) (OracleComp (Spec n))) := ⟨StateT.lift⟩
  rw [← QueryImpl.simulateQ_compose]
  have same : traceImpl (nativeDemand (n := n)) ∘ₛ embed =
      (embed (n := n)).liftTarget (StateT (List Message) (OracleComp (Spec n))) := by
    funext query before
    simp only [QueryImpl.compose, embed, simulateQ_spec_query, traceImpl, nativeDemand, Option.toList_none,
      List.append_nil, QueryImpl.liftTarget_apply]
    rfl
  rw [same, simulateQ_liftTarget]
  change (do let result ← simulateQ embed work; pure (result, log)) = _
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
local notation "compiler" => RegistrationNativePlatformServerFrontendCompiler.target (n := n)
  source view failure allocation erased helper sign writer reserve

private theorem native_service (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : Message) (before : RegistrationNativePlatformBoundCompiler.PublicState P) (log : List Message) :
    (simulateQ (traceImpl nativeDemand) ((compiler (.service control initial message)).run before)).run log =
      (fun result => (result, log ++ [message])) <$> (compiler (.service control initial message)).run before := by
  simp only [RegistrationNativePlatformServerFrontendCompiler.target, RegistrationNativePlatformServerFrontendCompiler.service, StateT.run, bind_apply, lift_apply,
    simulateQ_bind, simulateQ_spec_query, traceImpl, nativeDemand, bind_map_left, map_bind]
  simp only [bind_assoc, pure_bind, Option.toList_some]
  apply bind_congr
  intro choice
  cases choice with
  | none => simp only [pure_apply, simulateQ_pure, map_pure]
  | some choice => exact effects_silent _ _



/-- Every actual native SDK leaf emits precisely the material demand named by its reached service request. -/
theorem native_query (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (log : List Message) :
    (simulateQ (traceImpl nativeDemand) ((compiler query).run before)).run log =
      (fun result => (result, log ++ (serviceEvent query result.1).toList)) <$> (compiler query).run before := by
  cases query with
  | service control initial message =>
    simpa only [serviceEvent, Option.toList_some] using native_service source view failure allocation erased helper sign writer reserve control initial message before log
  | adHash pending =>
    simpa only [RegistrationNativePlatformServerFrontendCompiler.target, liftEffects, StateT.run, serviceEvent,
      Option.toList_none, List.append_nil, OracleSpec.Range, RegistrationNativePlatformServerFrontendProgram.Spec, RegistrationNativePlatformServerFrontendProgram.Reply] using
      effects_silent (n := n) ((RegistrationNativePlatformServerRestrictedService.adHash pending).run before) log
  | pin current =>
    simpa only [RegistrationNativePlatformServerFrontendCompiler.target, liftEffects, StateT.run, serviceEvent,
      Option.toList_none, List.append_nil, OracleSpec.Range, RegistrationNativePlatformServerFrontendProgram.Spec, RegistrationNativePlatformServerFrontendProgram.Reply] using
      effects_silent (n := n) ((RegistrationNativePlatformServerRestrictedService.pin current).run before) log
  | reserve =>
    simpa only [RegistrationNativePlatformServerFrontendCompiler.target, liftEffects, StateT.run, serviceEvent,
      Option.toList_none, List.append_nil, OracleSpec.Range, RegistrationNativePlatformServerFrontendProgram.Spec, RegistrationNativePlatformServerFrontendProgram.Reply] using
      effects_silent (n := n) ((RegistrationNativePlatformBoundCompiler.liftPlatform (RegistrationNativePlatformEffectCompiler.compile reserve)).run before) log
  | present keyId =>
    simpa only [RegistrationNativePlatformServerFrontendCompiler.target, liftEffects, StateT.run, serviceEvent,
      Option.toList_none, List.append_nil, OracleSpec.Range, RegistrationNativePlatformServerFrontendProgram.Spec, RegistrationNativePlatformServerFrontendProgram.Reply, PqxdhRecordLiftInterface.EnvEffects,
      OracleSpec.add_apply_inr, PqxdhRecordLiftInterface.CapabilitySpec] using
      effects_silent (n := n) ((RegistrationNativePlatformEffectCompiler.effect (.inr (.peerPresent keyId))).run before) log

private theorem native_dictionary :
    ((traceImpl (nativeDemand (n := n))).mapStateTBase compiler).flattenStateT =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler := by
  funext query before
  rcases before with ⟨current, log⟩
  change (((traceImpl (nativeDemand (n := n))).mapStateTBase compiler).flattenStateT query).run (current, log) =
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler query).run (current, log)
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run,
    native_query source view failure allocation erased helper sign writer reserve query current log]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged, StateT.run, Functor.map_map]


/-- The same actual demand sequence is retained through every adaptive SDK continuation, with all source state and failures. -/
theorem native_program (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (log : List Message) :
    (simulateQ (traceImpl nativeDemand) ((simulateQ compiler work).run before)).run log =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler) work).run (before, log) := by
  have actual := simulateQ_mapStateTBase_run_eq_map_flattenStateT (traceImpl (nativeDemand (n := n))) compiler work before log
  rw [native_dictionary source view failure allocation erased helper sign writer reserve] at actual
  exact actual


private theorem request_query (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : (RegistrationNativePlatformBoundCompiler.PublicState P) × List Message) :
    Prod.map id Prod.swap <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler query).run before =
    (((compiler).mapStateTBase (traceImpl serviceEvent)).flattenStateT query).run before.swap := by
  rcases before with ⟨current, log⟩
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged, traceImpl, StateT.run,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, Prod.swap, id_eq]


private theorem request_program (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (log : List Message) :
    (simulateQ compiler ((simulateQ (traceImpl serviceEvent) work).run log)).run before =
      (fun result => ((result.1, result.2.2), result.2.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler) work).run (before, log) := by
  have projected := map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged serviceEvent compiler)
    ((compiler).mapStateTBase (traceImpl serviceEvent)).flattenStateT Prod.swap
    (request_query source view failure allocation erased helper sign writer reserve) work (before, log)
  have natural := simulateQ_mapStateTBase_run_eq_map_flattenStateT compiler (traceImpl serviceEvent) work log before
  simp only [Prod.swap] at projected
  rw [← projected] at natural
  simpa only [Functor.map_map, Prod.map_def, Prod.swap, id_eq] using natural


/-- The actual native material-demand observer equals the executable same-run SDK request logger, preserving every source result and complete poststate. -/
theorem native_source (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (simulateQ (traceImpl nativeDemand) ((simulateQ compiler work).run before)).run [] =
      (fun result => ((result.1.1, result.2), result.1.2)) <$>
        (simulateQ compiler (requestLog work)).run before := by
  have actual := native_program (n := n) source view failure allocation erased helper sign writer reserve work before []
  have requested := congrArg (Functor.map
    (fun result : (X × List Message) × (RegistrationNativePlatformBoundCompiler.PublicState P) => ((result.1.1, result.2), result.1.2)))
    (request_program (n := n) source view failure allocation erased helper sign writer reserve work before [])
  simp only [Functor.map_map] at requested
  exact actual.trans requested.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.native_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.native_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.native_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.native_source

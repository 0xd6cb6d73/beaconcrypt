-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceWitness

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The original Server publication and frontend supply the true-install witness at the same returned peer handle. All original prefix/refusal outcomes remain in the traced source. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects WorldSpec)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem trace_bind_run {A B : Type} (work : OracleComp (WorldSpec n) A)
    (next : A → OracleComp (WorldSpec n) B) (slots : Handle → Option (Slot n)) :
    (slotTrace (work >>= next)).run slots = ((slotTrace work).run slots >>= fun result =>
      (slotTrace (next result.1)).run result.2) := by
  simp only [slotTrace, simulateQ_bind, StateT.run_bind]

private theorem trace_map_run {A B : Type} (work : OracleComp (WorldSpec n) A)
    (f : A → B) (slots : Handle → Option (Slot n)) :
    (slotTrace (f <$> work)).run slots = (fun result => (f result.1, result.2)) <$> (slotTrace work).run slots := by
  simp only [slotTrace, simulateQ_map, StateT.run_map]

/-- Internal supported-result rule over the two original source state layers, carrying the actual installation trace beside them. -/
def TracePost {S₁ S₂ A : Type}
    (work : StateT S₁ (StateT S₂ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) A)
    (post : A → (Handle → Option (Slot n)) → Prop) : Prop :=
  ∀ first second slots result, result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
    ((work.run first).run second))).run slots) → post result.1.1.1 result.2

private theorem trace_post_pure {S₁ S₂ A : Type} (value : A)
    (post : A → (Handle → Option (Slot n)) → Prop) (held : ∀ slots, post value slots) :
    TracePost (pure value : StateT S₁ (StateT S₂ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) A) post := by
  intro first second slots result reached
  change result ∈ support (pure (((value, first), second), slots) : OracleComp (WorldSpec n) _) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  cases reached
  exact held slots

private theorem trace_post_bind {S₁ S₂ A B : Type}
    (work : StateT S₁ (StateT S₂ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) A)
    (next : A → StateT S₁ (StateT S₂ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) B)
    (post : B → (Handle → Option (Slot n)) → Prop) (later : ∀ value, TracePost (next value) post) :
    TracePost (work >>= next) post := by
  intro first second slots result reached
  simp only [StateT.run_bind, simulateQ_bind] at reached
  rw [trace_bind_run] at reached
  obtain ⟨step, _, suffix⟩ := OracleComp.mem_support_bind_peel _ _ reached
  exact later step.1.1.1 step.1.1.2 step.1.2 step.2 result suffix

/-- The trace bit read after a successful frontend reply; all non-success replies impose no new requirement. -/
def TraceReplyPost {Encoded : Type}
    (reply : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply Encoded)
    (slots : Handle → Option (Slot n)) : Prop :=
  ∀ keyId encoded, reply = .ok (some (keyId, encoded)) → (slots (.peer keyId)).isSome = true

/-- Local service rule at one actual taken reference. All entering source states and traces are covered, so earlier frontend gates remain arbitrary. -/
def TraceServicePost {S Encoded : Type}
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Encoded)
    (reference : Key) : Prop :=
  ∀ control initial before slots result, result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
    ((service control reference initial).run before))).run slots) → ∀ reply,
      result.1.1 = .ok (.Ok reply) → (result.2 (.peer reply.key_id)).isSome = true

private theorem trace_finished_post {S Encoded : Type}
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Encoded)
    (reference : Key) (held : TraceServicePost service reference)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    TracePost (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial) TraceReplyPost := by
  intro first second slots result reached
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished, StateT.run_bind,
    StateT.run_lift, StateT.run_pure] at reached
  simp only [StateT.run, bind_assoc, pure_bind] at reached
  change result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
    ((service control reference initial).run second >>= fun value =>
      pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit value.1 first, value.2)))).run slots) at reached
  rw [bind_pure_comp, simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  intro keyId encoded successful
  rcases actual with ⟨⟨value, after⟩, reachedSlots⟩
  cases value with
  | fail error => cases successful
  | div => cases successful
  | ok value =>
    cases value with
    | Err previous => cases successful
    | Ok published =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit,
        RustM.ok.injEq, Option.some.injEq, Prod.mk.injEq] at successful
      rcases successful with ⟨sameId, _⟩
      subst keyId
      exact held control initial second slots _ called published rfl

private theorem trace_lookup_ready (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (success : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application = .ok (.Ok lookup)) :
    lookup.ready = ready := by
  cases next : pqxdh.server_next_key_id control with
  | fail error | div => simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, next, bind_tc_fail,
      bind_tc_div, reduceCtorEq] at success
  | ok outcome =>
    cases outcome with
    | Err previous =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, next, bind_tc_ok] at success
      cases success
    | Ok keyId =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, next, bind_tc_ok] at success
      change RustM.ok (core.result.Result.Ok ⟨control, pin, ready, application, keyId⟩) =
        RustM.ok (core.result.Result.Ok lookup) at success
      injection success with same
      injection same with same
      exact congrArg RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup.ready same.symm

private theorem trace_after_occupancy_post {S Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
        (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n))))
    (reserve : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Encoded)
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) (held : TraceServicePost service lookup.ready.reference) :
    TracePost (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) control lookup occupied) TraceReplyPost := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  split
  · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
  · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
  · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
  · apply trace_post_bind
    intro hashed
    split
    · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
    · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
    · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
    · apply trace_post_bind
      intro admitted
      split
      · exact trace_finished_post service _ held _ _
      · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)

private theorem trace_after_pin_post {S Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
        (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n))))
    (reserve : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Bool)
    (present : U64 → StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Encoded)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (current : RustM (core.option.Option session.ServerAuthenticationPin))
    (held : TraceServicePost service ready.reference) :
    TracePost (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) control ready application current) TraceReplyPost := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases current with
  | fail error => exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
  | div => exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
  | ok current =>
    cases current with
    | none => exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
    | some chosen =>
      dsimp only
      cases began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control chosen ready application with
      | fail error => exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
      | div => exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
      | ok result =>
        cases result with
        | Err previous => exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)
        | Ok lookup =>
          dsimp only
          have same := trace_lookup_ready control chosen ready application lookup began
          split
          · apply trace_post_bind
            intro occupied
            apply trace_after_occupancy_post hash reserve service control lookup occupied
            simpa only [same] using held
          · exact trace_post_pure _ _ (by intro slots keyId encoded same; cases same)

/-- The complete original frontend gate only succeeds via the service at the SAME taken ready reference; the reached trace is kept at every callback cut. -/
theorem frontend_complete_trace_post {S Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (pin : session.ServerAuthenticationPin → StateT S
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) Bool)
    (present : U64 → StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Encoded)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (held : TraceServicePost service ready.reference) :
    TracePost (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
      hash pin reserve present service ready application) TraceReplyPost := by
  intro first second slots result reached
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run] at reached
  have stage : TracePost (do
      let current ← StateT.lift (pin first.pin)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
        (fun request => StateT.lift (hash request)) (StateT.lift reserve) (fun keyId => StateT.lift (present keyId))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) first.control ready application current) TraceReplyPost := by
    apply trace_post_bind
    intro current
    exact trace_after_pin_post _ _ _ service first.control ready application current held
  apply stage first second slots result
  simpa only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] using reached

/-- The one-use original frontend has the successful trace postcondition once its actually taken reference supplies the service rule. Failed take/application/gate cases remain unchanged. -/
theorem frontend_build_trace_post {S Encoded : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (pin : session.ServerAuthenticationPin → StateT S
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) Bool)
    (present : U64 → StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) Encoded)
    (handle : Nat) (application : Option (Slice U8))
    (first : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (held : ∀ ready, (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle first).1 = some ready →
      TraceServicePost service ready.reference)
    (second : S) (slots : Handle → Option (Slot n)) (result)
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle application).run first).run second))).run slots)) :
    TraceReplyPost result.1.1.1 result.2 := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run] at reached
  rcases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle first with ⟨moved, current⟩
  simp only [taken] at reached
  cases moved with
  | none => exact trace_post_pure _ TraceReplyPost (by intro slots keyId encoded same; cases same) current second slots result reached
  | some ready =>
    cases application with
    | none => exact trace_post_pure _ TraceReplyPost (by intro slots keyId encoded same; cases same) current second slots result reached
    | some app =>
      exact frontend_complete_trace_post hash pin reserve present service ready app (held ready (by simp only [taken]))
        current second slots result reached

section Server
variable {E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private def envLift : QueryImpl (EnvEffects n) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) :=
  fun query => (RegistrationNativePlatformEffectCompiler.Spec n).query (.inl query)

private theorem target_after_run {A : Type}
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (work : OracleComp (EnvEffects n) A) (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
      (simulateQ RegistrationNativePlatformPairedServerCompiler.forward work)).run before =
      (fun result => (result, before)) <$> simulateQ envLift work := by
  rw [← QueryImpl.simulateQ_compose]
  have same : RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output ∘ₛ
      RegistrationNativePlatformPairedServerCompiler.forward =
      (envLift.liftTarget (StateT (RegistrationNativePlatformBoundCompiler.PublicState P)
        (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)))) := rfl
  rw [same, simulateQ_liftTarget]
  change (simulateQ envLift work >>= fun value => pure (value, before)) = _
  exact bind_pure_comp _ _

omit primitive in
private theorem collapse_after {A : Type}
    (work : OracleComp (EnvEffects n) A) :
    simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
      (simulateQ (envLift (n := n)) work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, envLift,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect]
    exact bind_congr ih

private theorem paired_stage_run {A : Type}
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (after : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)) → OracleComp (EnvEffects n) A)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
      (simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
        (do
          let published ← OracleComp.lift ((RegistrationNativePlatformPairedServerCompiler.WorkSpec n).query (.inl ()))
          simulateQ RegistrationNativePlatformPairedServerCompiler.forward (after published)))).run before =
      (do
        let published ← simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
          ((RegistrationNativePlatformBoundCompiler.compile source view failure allocation erased helper sign writer initial output).run before)
        let reply ← after published.1
        pure (reply, published.2)) := by
  change simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
    ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
      (do
        let published ← OracleComp.lift ((RegistrationNativePlatformPairedServerCompiler.WorkSpec n).query (.inl ()))
        simulateQ RegistrationNativePlatformPairedServerCompiler.forward (after published))).run before) = _
  simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPairedServerCompiler.target,
    StateT.run_bind, target_after_run, simulateQ_map, collapse_after, bind_pure_comp]
  rfl


/-- The actual complete hidden Server branch has trace presence whenever its actual public insertion reply succeeds. The prefix retains its original full outcomes and reached publication state. -/
theorem server_hidden_branch_trace_success (control : pqxdh.ServerState) (slot : Slot n)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (slots : Handle → Option (Slot n))
    (result : (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)) × RegistrationNativePlatformBoundCompiler.PublicState P) ×
      (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.hidden ⟨slot, material⟩))).run before))).run slots))
    (reply : peer.PublishedPeer (alloc.vec.Vec U8)) (successful : result.1.1 = .ok (.Ok reply)) :
    (result.2 (.peer reply.key_id)).isSome = true := by
  simp only [RegistrationNativePlatformServerRestrictedService.branch, RegistrationNativePlatformPairedServerCompiler.hidden] at reached
  rw [paired_stage_run] at reached
  rw [simulateQ_bind, trace_bind_run] at reached
  obtain ⟨published, _, suffix⟩ := OracleComp.mem_support_bind_peel _ _ reached
  simp only [bind_pure_comp, simulateQ_map, trace_map_run, support_map] at suffix
  obtain ⟨actual, called, rfl⟩ := suffix
  exact server_after_trace_success control slot published.1.1 published.2 actual called reply successful

/-- At the actual service lookup, success with a selected hidden slot supplies the same returned peer's true-install trace bit. A missing cached output cannot produce a successful service reply. -/
theorem server_service_trace_success (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : State n mlSource KemSK P) (control : pqxdh.ServerState) (reference : Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (slot : Slot n)
    (assigned : slotOf true entry reference = some slot)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (slots : Handle → Option (Slot n))
    (result : (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)) × RegistrationNativePlatformBoundCompiler.PublicState P) ×
      (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (slotOf true) source view failure allocation erased helper sign writer hmac entry control reference initial).run before))).run slots))
    (reply : peer.PublishedPeer (alloc.vec.Vec U8)) (successful : result.1.1 = .ok (.Ok reply)) :
    (result.2 (.peer reply.key_id)).isSome = true := by
  cases cached : lookup source hmac entry.entries reference with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, cached] at reached
    change result ∈ support (pure ((.ok (.Err control), before), slots) : OracleComp (WorldSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | some output =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, cached,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf, assigned] at reached
    exact server_hidden_branch_trace_success source view failure allocation erased helper sign writer control slot initial
      (PqxdhDeploymentHiddenLayout.splitOutput output).1 before slots result reached reply successful

/-- The actual selected service satisfies the local traced frontend rule at its own reference. The assigned slot is a local source case, to be supplied internally from the successful log witness. -/
theorem server_service_trace_post (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : State n mlSource KemSK P) (reference : Key) (slot : Slot n)
    (assigned : slotOf true entry reference = some slot) :
    TraceServicePost (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (slotOf true) source view failure allocation erased helper sign writer hmac entry) reference := by
  intro control initial before slots result reached reply successful
  exact server_service_trace_success source view failure allocation erased helper sign writer hmac entry control reference initial
    slot assigned before slots result reached reply successful

/-- The complete actual Server frontend retains the same taken reference and obtains the trace bit from its actual successful service reply. All pin/hash/reservation/occupancy gates remain original. -/
theorem server_frontend_trace_success (hmac : PqxdhSecretInputKdf.HmacSha512)
    (reservePeer : StateT P ProbComp Bool) (entry : State n mlSource KemSK P)
    (handle : Nat) (application : Option (Slice U8))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (taken : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle entry.front).1 = some ready)
    (slot : Slot n) (assigned : slotOf true entry ready.reference = some slot)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (slots : Handle → Option (Slot n)) (result)
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      (((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend (slotOf true) source view failure
        allocation erased reservePeer sign helper writer hmac entry handle application).run entry.front).run before))).run slots)) :
    TraceReplyPost result.1.1.1 result.2 := by
  apply frontend_build_trace_post _ _ _ _ _ handle application entry.front _ before slots result reached
  intro moved movedFound
  have same := Option.some.inj (movedFound.symm.trans taken)
  cases same
  exact server_service_trace_post source view failure allocation erased helper sign writer hmac entry ready.reference slot assigned

end Server

/-- The actual complete entry Build exposes the same successful hidden-install trace witness. Source state reconstruction cannot fabricate a public success or alter the reached trace. -/
theorem world_build_trace_success {ι E : Type} {base : OracleSpec ι} [primitive : AdapterSealPrimitive.Operations]
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (slots : Handle → Option (Slot n))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (taken : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).1 = some ready)
    (slot : Slot n) (assigned : slotOf true before ready.reference = some slot) (result)
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build (slotOf true) setup credential view failure
        allocation erased reservePeer helper writer hmac handle application).run before))).run slots)) :
    TraceReplyPost result.1.1 result.2 := by
  change result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
    ((fun reached => (reached.1.1, { before with
      front := reached.1.2
      world := { before.world with world :=
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld before.world, reached.2.1) }
      platform := reached.2.2
      inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight })) <$>
      (((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend (slotOf true) setup.source view failure
        allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer hmac before handle application).run
          before.front).run (before.world.world.2, before.platform))))).run slots) at reached
  rw [simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact server_frontend_trace_success setup.source view failure allocation erased helper
    (RegistrationNativeMldsa.owned mlSource credential) writer hmac reservePeer before handle application ready taken
    slot assigned (before.world.world.2, before.platform) slots actual called
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TracePost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TracePost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TracePost excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceReplyPost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceReplyPost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceReplyPost excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceServicePost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceServicePost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceServicePost excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_complete_trace_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_complete_trace_post

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_complete_trace_post excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_trace_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_trace_post

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_trace_post includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_complete_trace_post]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_branch_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_branch_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_branch_trace_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_trace_success]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_trace_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_branch_trace_success]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_trace_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_trace_post

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_trace_post includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_trace_success]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_trace_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_build_trace_post]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_trace_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_trace_success]

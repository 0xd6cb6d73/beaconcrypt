-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFixedControllers

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The original one-use Build frontend uses the same reached service callback under the internal material/fallback relation. Its actual take controls the in-flight update; all publication, refusal and arbitrary platform outcomes remain in the original program. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open BeaconcryptCore.Refinement
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E World : Type}
variable [primitive : AdapterSealPrimitive.Operations]

/-- The actual hidden completion service depends only on memo material and exact concrete fallback. The supported memo supplies any aliased fallback origin internally. -/
theorem hidden_service_memo
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (supported : EntryMemoSupported first)
    (control : pqxdh.ServerState) (reference : Key) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (slotOf true) source view failure allocation erased helper sign writer hmac first control reference initial).run before =
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (slotOf true) source view failure allocation erased helper sign writer hmac second control reference initial).run before := by
  have sharedSlot := entry_slot_eq first second related.1 true reference
  cases assigned : slotOf true first reference with
  | none =>
    have full := supported_fallback_lookup source hmac first second related supported reference assigned
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, full, sharedSlot]
  | some slot =>
    cases cached : lookup source hmac first.entries reference with
    | none =>
      have missing := entry_lookup_none source hmac first second related.1 reference
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, cached, missing.mp cached]
    | some output =>
      obtain ⟨other, secondCached, material⟩ := entry_lookup_pair source hmac first second related.1 reference output cached
      exact hidden_server_callback_material source view failure allocation erased helper sign writer hmac first second
        control reference initial before output other slot cached secondCached assigned (sharedSlot ▸ assigned) material

/-- The complete original hidden Build frontend is the same stateful program for related memos. No platform, publication or refusal result is replaced. -/
theorem hidden_build_frontend
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (supported : EntryMemoSupported first) (handle : Nat) (application : Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
      (slotOf true) source view failure allocation erased reservePeer sign helper writer hmac first handle application =
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
      (slotOf true) source view failure allocation erased reservePeer sign helper writer hmac second handle application := by
  have service : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (slotOf true) source view failure allocation erased helper sign writer hmac first =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (slotOf true) source view failure allocation erased helper sign writer hmac second := by
    funext control reference initial before
    exact hidden_service_memo source view failure allocation erased helper sign writer hmac first second related supported
      control reference initial before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
  rw [service]

private def buildUpdate (before : State n mlSource KemSK P) (handle : Nat)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (reachedState : RegistrationNativePlatformBoundCompiler.PublicState P) : State n mlSource KemSK P :=
  {before with
    front := front
    world := {before.world with world :=
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld before.world, reachedState.1)}
    platform := reachedState.2
    inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight}

omit primitive in
private theorem build_update_relation (first second : State n mlSource KemSK P)
    (related : EntryMemoRelation first second)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs first)
    (handle : Nat) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (reachedState : RegistrationNativePlatformBoundCompiler.PublicState P) :
    EntryMemoRelation (buildUpdate first handle front reachedState) (buildUpdate second handle front reachedState) := by
  refine ⟨⟨?_, related.1.2⟩, ?_⟩
  · calc
      entryFrame (buildUpdate first handle front reachedState) = entryFrame (buildUpdate (entryFrame first) handle front reachedState) := rfl
      _ = entryFrame (buildUpdate (entryFrame second) handle front reachedState) :=
        congrArg (fun state => entryFrame (buildUpdate state handle front reachedState)) related.1.1
      _ = entryFrame (buildUpdate second handle front reachedState) := rfl
  · intro reference received atom assigned
    rcases RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_received handle first live with unchanged | ⟨key, grown, old⟩
    · have prior : reference ∈ first.inFlight := by
        simpa only [buildUpdate, unchanged] using received
      have stable := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_grows first
        (buildUpdate first handle front reachedState) reference []
        (by simpa only [buildUpdate, List.nil_append] using unchanged) prior
      exact related.2 reference prior atom (by rw [← stable]; exact assigned)
    · have member : reference = key ∨ reference ∈ first.inFlight := by
        simpa only [buildUpdate, grown, List.mem_cons] using received
      have prior : reference ∈ first.inFlight := member.elim (fun same => same ▸ old) id
      have stable := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_grows first
        (buildUpdate first handle front reachedState) reference [key] grown prior
      exact related.2 reference prior atom (by rw [← stable]; exact assigned)

omit primitive in
private theorem build_update_fixed (before : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (holds : EntryFixedInvariant before alloc)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (handle : Nat) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (reachedState : RegistrationNativePlatformBoundCompiler.PublicState P) :
    EntryFixedInvariant (buildUpdate before handle front reachedState) alloc := by
  have embedded : EntryPointInvariant before (alloc, ∅) :=
    ⟨holds.1, holds.2.1, holds.2.2, fun _ _ => rfl⟩
  have taken := (take_point_invariant handle before (alloc, ∅) embedded live).1
  have after := entry_point_invariant_frame _ (buildUpdate before handle front reachedState) (alloc, ∅) taken rfl rfl
  exact ⟨after.1, after.2.1, after.2.2.1⟩

omit primitive in
private theorem fixed_forward {S A : Type}
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (initial : World) :
    (entryFixedProbHandler world outputs (fun (_ : Unit) => entryPointLift work) ()).run ((before, alloc), initial) =
      (fun result => (result.1.1, ((result.1.2, alloc), result.2))) <$>
        (simulateQ world (work.run before)).run initial := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ world ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (entryPointFixed outputs) (simulateQ entryPointEnv (work.run before))).run alloc)).run initial = _
  rw [entry_point_fixed_env]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

omit primitive in
private theorem fixed_build_original_support {A : Type}
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n A) (before : World)
    (result : A × World) (reached : result ∈ support ((simulateQ world work).run before)) :
    result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset world work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

section Build
variable {ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
local notation "actualBuild" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
  (slotOf true) setup credential view failure allocation erased reservePeer helper writer hmac handle application

/-- The complete original hidden Build callback couples its actual public reply, frontend, signing/platform state, memo and D2 allocator. Live-token coverage internally supplies the take invariant; every original failure, refusal and publication outcome is retained. -/
theorem entry_fixed_build_relation
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => entryPointLift actualBuild) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => entryPointLift actualBuild) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  rcases related with ⟨related, allocated, firstInv, secondInv, firstLive, secondLive, shared⟩
  change firstAlloc = secondAlloc at allocated
  change before = other at shared
  subst secondAlloc
  subst other
  have fronts : first.front = second.front := congrArg (fun state => state.front) related.1.1
  have locals : first.world = second.world := congrArg (fun state => state.world) related.1.1
  have platforms : first.platform = second.platform := congrArg (fun state => state.platform) related.1.1
  let frontRun (entering : State n mlSource KemSK P) :=
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend (slotOf true) setup.source
      view failure allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential)
      helper writer hmac entering handle application).run entering.front).run (entering.world.world.2, entering.platform)
  have sameFront : frontRun first = frontRun second := by
    dsimp only [frontRun]
    rw [hidden_build_frontend setup.source view failure allocation erased reservePeer helper
      (RegistrationNativeMldsa.owned mlSource credential) writer hmac first second related firstInv.2.1 handle application,
      fronts, locals, platforms]
  have firstSource : (actualBuild).run first =
      (fun result => (result.1.1, buildUpdate first handle result.1.2 result.2)) <$> frontRun second := by
    change (fun result => (result.1.1, buildUpdate first handle result.1.2 result.2)) <$> frontRun first = _
    rw [sameFront]
  have secondSource : (actualBuild).run second =
      (fun result => (result.1.1, buildUpdate second handle result.1.2 result.2)) <$> frontRun second := rfl
  rw [fixed_forward, fixed_forward, firstSource, secondSource]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result reached
  have original := fixed_build_original_support world (frontRun second) before result reached
  have leftReached : (result.1.1.1, buildUpdate first handle result.1.1.2 result.1.2) ∈
      support ((actualBuild).run first) := by
    rw [firstSource, support_map]
    exact ⟨result.1, original, rfl⟩
  have rightReached : (result.1.1.1, buildUpdate second handle result.1.1.2 result.1.2) ∈
      support ((actualBuild).run second) := by
    rw [secondSource, support_map]
    exact ⟨result.1, original, rfl⟩
  have firstClosed := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_step (slotOf true)
    setup credential view failure allocation erased reservePeer helper writer hmac handle application first firstLive _ leftReached
  have secondClosed := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_step (slotOf true)
    setup credential view failure allocation erased reservePeer helper writer hmac handle application second secondLive _ rightReached
  exact ⟨rfl, build_update_relation first second related firstLive handle result.1.1.2 result.1.2, rfl,
    build_update_fixed first firstAlloc firstInv firstLive handle result.1.1.2 result.1.2,
    build_update_fixed second firstAlloc secondInv secondLive handle result.1.1.2 result.1.2,
    firstClosed.1, secondClosed.1, rfl⟩

end Build

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_service_memo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_service_memo

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_service_memo includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_callback_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_build_frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_build_frontend

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_build_frontend includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_service_memo]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_build_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_build_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_build_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_step]

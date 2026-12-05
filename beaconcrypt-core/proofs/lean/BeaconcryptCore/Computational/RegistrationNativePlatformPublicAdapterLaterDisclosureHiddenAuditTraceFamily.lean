-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwners
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceWorld

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Successful Build/Finish native entries retain actual saved-log/true-install trace witnesses through the original raw callback family. Failed early owner notes do not acquire a presence requirement. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem trace_map_run {A B : Type} (work : OracleComp (WorldSpec n) A)
    (f : A → B) (slots : Handle → Option (Slot n)) :
    (slotTrace (f <$> work)).run slots = (fun result => (f result.1, result.2)) <$> (slotTrace work).run slots := by
  simp only [slotTrace, simulateQ_map, StateT.run_map]

/-- The actual Build note only prepends; it never removes a successful witness already in the log. -/
theorem build_note_log_grows (session : Nat) (entry : State n mlSource KemSK P)
    (reply : Option PqxdhServerRegistrationPublication.Response) (log : Log n) :
    ∀ install ∈ log, install ∈ buildNote session entry reply log := by
  intro install member
  simp only [buildNote]
  split
  · exact List.mem_cons_of_mem _ member
  · exact member

/-- An actual successful Build's saved reference and conditional physical trace bit form the exact new note witness. -/
theorem build_note_trace_witness (session : Nat) (entry : State n mlSource KemSK P)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (taken : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session entry).1 = some ready)
    (response : PqxdhServerRegistrationPublication.Response) (log : Log n) (slots : Handle → Option (Slot n))
    (covered : ∀ slot, slotOf true entry ready.reference = some slot → (slots (.peer response.keyId)).isSome = true) :
    TraceWitness (.peer response.keyId) (buildNote session entry (some response) log) slots := by
  refine ⟨⟨.peer response.keyId, ready.reference, slotOf true entry ready.reference⟩, ?_, rfl, ?_⟩
  · simp only [buildNote, taken, List.mem_cons, true_or]
  · intro saved
    cases assigned : slotOf true entry ready.reference with
    | none => simp only [assigned, Option.isSome_none, Bool.false_eq_true] at saved
    | some slot => exact covered slot assigned

/-- Any original tapped callback preserves all earlier successful witnesses when its note only extends the log. No source effect is omitted and no new final premise is introduced. -/
theorem tap_preserves_trace_coverage {A : Type} (transcript : List RegistrationNativeInterface.Entry)
    (work : StateT (State n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (note : State n mlSource KemSK P → A → Log n → Log n)
    (grows : ∀ entry reply log install, install ∈ log → install ∈ note entry reply log)
    (before : State n mlSource KemSK P × Log n) (slots : Handle → Option (Slot n))
    (result : (A × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift ((tap work note).run before))).run slots))
    (held : TraceEntryCoverage transcript before.2 slots) : TraceEntryCoverage transcript result.1.2.2 result.2 := by
  have sourceEq : (tap work note).run before =
      (fun result => (result.1, (result.2, note before.1 result.1 before.2))) <$> work.run before.1 := rfl
  rw [sourceEq, simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  apply trace_entry_coverage_grows transcript before.2 _ slots actual.2 _ _ held
  · exact grows before.1 actual.1.1 before.2
  · intro handle present
    exact slot_trace_persists _ slots handle present actual called

/-- A new Build ledger entry imposes a trace obligation only for its actual successful public response. -/
theorem build_entry_trace_grant (session : Nat) (payload : Option Pqxdh.Bytes)
    (reply : Option PqxdhServerRegistrationPublication.Response) (log : Log n) (slots : Handle → Option (Slot n))
    (covered : ∀ response, reply = some response → TraceWitness (.peer response.keyId) log slots) :
    TraceEntryGrant (⟨.inl (.inr (.build session payload)), reply⟩ : RegistrationNativeInterface.Entry) log slots := by
  constructor
  · intro other message response same
    have query := congrArg (fun entry : RegistrationNativeInterface.Entry => entry.1) same
    simp only [Sum.inl.injEq, Sum.inr.injEq, RegistrationNativeInterface.Command.build.injEq] at query
    rcases query with ⟨sameSession, samePayload⟩
    subst other
    subst message
    have value : reply = some response := by
      simpa only [RegistrationNativeInterface.Entry.mk.injEq, heq_eq_eq, true_and] using same
    exact covered response value
  · intro owner raw bytes same
    have query := congrArg (fun entry : RegistrationNativeInterface.Entry => entry.1) same
    cases query

/-- The original public raw Build response preserves the successful typed peer identifier. All Rust failure and absent-reply cases remain impossible successes. -/
theorem build_reply_success (reply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (response : PqxdhServerRegistrationPublication.Response)
    (successful : RegistrationNativeRawAdapter.responseOption
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply reply) = some response) :
    ∃ keyId encoded, reply = .ok (some (keyId, encoded)) ∧ response.keyId = keyId := by
  cases reply with
  | fail error | div =>
    simp only [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply, bind_tc_fail, bind_tc_div, Option.map_none,
      reduceCtorEq] at successful
  | ok reply =>
    cases reply with
    | none =>
      simp only [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply, bind_tc_ok, Option.map_none,
        reduceCtorEq] at successful
    | some pair =>
      rcases pair with ⟨keyId, encoded⟩
      simp only [RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply, bind_tc_ok, Option.map_some,
        Option.some.injEq] at successful
      subst response
      exact ⟨keyId, encoded, rfl, rfl⟩

private theorem traced_env_support {A : Type}
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n A)
    (slots : Handle → Option (Slot n)) (result : A × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift work)).run slots)) : result.1 ∈ support work := by
  apply count_support_simulate effectLift work
  exact slot_trace_value_support _ slots result reached

section Build
variable {ι E : Type} {base : OracleSpec ι} [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (session : Nat) (application : Option (Slice U8))
local notation "build" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build (slotOf true)
  setup credential view failure allocation erased reservePeer helper writer hmac session application

private theorem world_build_taken (before : State n mlSource KemSK P)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (reached : result ∈ support ((build).run before)) (keyId : U64) (encoded : alloc.vec.Vec U8)
    (successful : result.1 = .ok (some (keyId, encoded))) :
    ∃ ready, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session before).1 = some ready := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build at reached
  dsimp only [StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨front, called, returned⟩ := reached
  subst returned
  exact frontend_taken _ _ _ _ _ session application before.front (before.world.world.2, before.platform) front called
    ⟨keyId, encoded, successful⟩

/-- The original complete raw Build callback supplies the actual new note witness. Successful take and slot selection are derived internally from its supported original reply and saved pre-state. -/
theorem world_raw_build_trace_witness (before : State n mlSource KemSK P) (log : Log n)
    (slots : Handle → Option (Slot n))
    (result : (Option PqxdhServerRegistrationPublication.Response × State n mlSource KemSK P) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      (((fun reply => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply reply)) <$> build).run before))).run slots))
    (response : PqxdhServerRegistrationPublication.Response) (successful : result.1.1 = some response) :
    TraceWitness (.peer response.keyId) (buildNote session before (some response) log) result.2 := by
  rw [StateT.run_map, simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  obtain ⟨keyId, encoded, reply, sameId⟩ := build_reply_success actual.1.1 response successful
  have direct := traced_env_support _ slots actual called
  obtain ⟨ready, taken⟩ := world_build_taken setup credential view failure allocation erased reservePeer helper writer hmac session application
    before actual.1 direct keyId encoded reply
  apply build_note_trace_witness session before ready taken response log actual.2
  intro slot assigned
  have covered := world_build_trace_success setup credential view failure allocation erased reservePeer helper writer hmac session application
    before slots ready taken slot assigned actual called
  simpa only [sameId] using covered keyId encoded reply

local notation "rawBuild" =>
  (fun reply => RegistrationNativeRawAdapter.responseOption
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply reply)) <$> build

/-- The actual tapped raw Build commits the SAME successful response's saved pre-state note and actual true-install trace witness. -/
theorem ghost_raw_build_trace_witness (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n))
    (result : (Option PqxdhServerRegistrationPublication.Response × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((tap (rawBuild) (fun entry reply log => buildNote session entry reply log)).run before))).run slots))
    (response : PqxdhServerRegistrationPublication.Response) (successful : result.1.1 = some response) :
    TraceWitness (.peer response.keyId) result.1.2.2 result.2 := by
  have sourceEq : (tap (rawBuild) (fun entry reply log => buildNote session entry reply log)).run before =
      (fun result => (result.1, (result.2, buildNote session before.1 result.1 before.2))) <$> (rawBuild).run before.1 := rfl
  rw [sourceEq, simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have witness := world_raw_build_trace_witness setup credential view failure allocation erased reservePeer helper writer hmac session application
    before.1 before.2 slots actual called response successful
  change actual.1.1 = some response at successful
  simpa only [successful] using witness

/-- The complete original tapped raw Build preserves prior successful native history and supplies its actual current Build entry's witness. The payload is retained as native transcript data. -/
theorem ghost_raw_build_history_trace_coverage (transcript : List RegistrationNativeInterface.Entry)
    (payload : Option Pqxdh.Bytes) (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n))
    (result : (Option PqxdhServerRegistrationPublication.Response × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((tap (rawBuild) (fun entry reply log => buildNote session entry reply log)).run before))).run slots))
    (held : TraceEntryCoverage transcript before.2 slots) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.build session payload)), result.1.1⟩]) result.1.2.2 result.2 := by
  apply trace_entry_coverage_append
  · apply tap_preserves_trace_coverage transcript (rawBuild) (fun entry reply log => buildNote session entry reply log)
      _ before slots result reached held
    intro entry reply log install member
    exact build_note_log_grows session entry reply log install member
  · exact build_entry_trace_grant session payload result.1.1 result.1.2.2 result.2
      (fun response successful => ghost_raw_build_trace_witness setup credential view failure allocation erased reservePeer helper writer hmac session application
        before slots result reached response successful)

end Build

/-- Other native command kinds introduce no successful Build/Finish trace obligation. This query-shape condition is discharged by the actual command constructor. -/
theorem other_entry_trace_grant (query : RegistrationNativeInterface.Spec.Domain)
    (reply : RegistrationNativeInterface.FullSpec.Range (.inl query)) (log : Log n) (slots : Handle → Option (Slot n))
    (notBuild : ∀ session payload, query ≠ .inr (.build session payload))
    (notFinish : ∀ index raw, query ≠ .inr (.finish index raw)) :
    TraceEntryGrant (⟨.inl query, reply⟩ : RegistrationNativeInterface.Entry) log slots := by
  constructor
  · intro session payload response same
    exact False.elim (notBuild session payload (entry_build_query query reply session payload response same))
  · intro index raw bytes same
    exact False.elim (notFinish index raw (entry_finish_query query reply index raw bytes same))

/-- Restricting the history invariant to its original prefix never changes the reached log or actual trace. -/
theorem trace_entry_coverage_prefix (transcript : List RegistrationNativeInterface.Entry)
    (entry : RegistrationNativeInterface.Entry) (log : Log n) (slots : Handle → Option (Slot n))
    (held : TraceEntryCoverage (transcript ++ [entry]) log slots) : TraceEntryCoverage transcript log slots := by
  constructor
  · intro session payload response built
    exact held.1 session payload response (List.mem_append_left _ built)
  · intro index owner raw finished
    exact held.2 index owner raw (finishEntry_old transcript entry index owner raw finished)
section OwnerFamily
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (OwnersAligned)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World jointRun)
variable {ι E : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

/-- The actual raw environment callback preserves owner/public-index alignment for arbitrary hidden-slot routing. The proof uses the original generic callback frame facts, with all Rust and parse failures retained. -/
theorem family_owner_alignment (hide : State n mlSource KemSK P → Key → Option (Slot n)) (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (environment : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.EnvLow query)
    (e : State n mlSource KemSK P) (w : World n) (aligned : OwnersAligned e w) :
    ∀ result ∈ support ((jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure
      allocation reserveRegistration reservePeer erased helper
      hide exposed query)).run (e, w)),
      OwnersAligned result.2.1 result.2.2 := by
  rcases query with (coin | command) | result
  · exact False.elim environment
  · cases command with
    | create edPin mlPin keyId =>
      exact create_quiet_aligned setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge
        writer edPin mlPin keyId e w aligned
    | bundle index =>
      exact frame_aligned _ (bundle_quiet_keeps setup checks representation created selected prepared.pairs prepared.publicKey
        prepared.challenge writer index) e w aligned
    | hmac key message =>
      exact frame_aligned _ (hmac_quiet_keeps setup checks representation created selected prepared.pairs prepared.publicKey
        prepared.challenge writer key message) e w aligned
    | accept raw =>
      unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
      cases packet : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none =>
        simp only [packet]
        exact frame_aligned _ (keeps_pure ownerIndices none) e w aligned
      | some init =>
        simp only [packet]
        exact frame_aligned _ (keeps_map ownerIndices _ _ (accept_indices setup checks representation created.seed selected
          prepared.pairs prepared.publicKey prepared.challenge exposed reserveRegistration init)) e w aligned
    | build session payload =>
      exact frame_aligned _ (keeps_map ownerIndices _ _ (build_indices setup credential keyView failure allocation erased
        reservePeer helper writer hide
        setup.hmac session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))) e w aligned
    | finish index raw =>
      exact frame_aligned _ (keeps_map ownerIndices _ _ (finish_indices
        hide setup selected prepared.pairs
        prepared.publicKey prepared.challenge exposed _ index _)) e w aligned
    | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ => exact False.elim environment
  · exact False.elim environment

/-- The actual indexed-template Build branch preserves prior successful native history and supplies its current successful response witness. Its original raw application conversion and pre-state note remain. -/
theorem template_build_trace_coverage (selectedAccept ordinal session : Nat)
    (payload : Option (alloc.vec.Vec U8)) (transcript : List RegistrationNativeInterface.Entry)
    (historyPayload : Option Pqxdh.Bytes) (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n))
    (result : (Option PqxdhServerRegistrationPublication.Response × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostTemplateWith setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge writer
        credential keyView failure allocation reserveRegistration reservePeer erased helper (slotOf true) selectedAccept
        (.inl (ordinal, .inl (.inr (.build session payload))))).run before))).run slots))
    (held : TraceEntryCoverage transcript before.2 slots) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.build session historyPayload)), result.1.1⟩]) result.1.2.2 result.2 := by
  exact ghost_raw_build_history_trace_coverage setup credential keyView failure allocation erased reservePeer helper writer setup.hmac session
    (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) transcript historyPayload before slots result reached held

/-- The actual indexed-template Finish branch retains the same successful-history witness through its original response parsing and early-note handler. Owner addressing is internally provided by actual alignment. -/
theorem template_finish_trace_coverage (selectedAccept ordinal index : Nat) (raw : alloc.vec.Vec U8)
    (transcript : List RegistrationNativeInterface.Entry) (historyRaw : Pqxdh.Bytes)
    (before : State n mlSource KemSK P × Log n) (slots : Handle → Option (Slot n))
    (result : (Option Pqxdh.Bytes × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostTemplateWith setup checks representation created selected prepared.pairs prepared.publicKey prepared.challenge writer
        credential keyView failure allocation reserveRegistration reservePeer erased helper (slotOf true) selectedAccept
        (.inl (ordinal, .inl (.inr (.finish index raw))))).run before))).run slots))
    (addresses : ∀ owner, before.1.beacons[index]? = some owner → owner.worldOwner = index)
    (held : TraceEntryCoverage transcript before.2 slots) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.finish index historyRaw)), result.1.1⟩]) result.1.2.2 result.2 := by
  let old := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon (n := n) (mlSource := mlSource) (P := P)
    setup selected prepared.pairs prepared.publicKey prepared.challenge
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, .inl (.inr (.finish index raw)))))
  exact ghost_raw_finish_history_trace_coverage setup setup.hmac old
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index
    (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
    transcript historyRaw before slots result reached addresses held

end OwnerFamily
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_note_log_grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_note_log_grows

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_note_log_grows excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_note_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_note_trace_witness

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_note_trace_witness excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.tap_preserves_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.tap_preserves_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.tap_preserves_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_grows]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_entry_trace_grant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_entry_trace_grant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_entry_trace_grant excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_reply_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_reply_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_reply_success excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_raw_build_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_raw_build_trace_witness

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_raw_build_trace_witness includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_trace_success]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_trace_witness

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_trace_witness includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_raw_build_trace_witness]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_history_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_history_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_history_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_trace_witness]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.other_entry_trace_grant' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.other_entry_trace_grant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.other_entry_trace_grant excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_prefix includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_old]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_owner_alignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_owner_alignment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_owner_alignment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.finish_indices]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_build_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_build_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_build_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_build_history_trace_coverage]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_finish_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_finish_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_finish_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_finish_history_trace_coverage]

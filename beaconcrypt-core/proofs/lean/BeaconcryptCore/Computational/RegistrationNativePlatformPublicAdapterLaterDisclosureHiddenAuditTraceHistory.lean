-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceTemplate

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Successful native Build/Finish entries obtain actual saved-log and hidden-install trace witnesses through the original lowering and gated ledger execution. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

section History
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA OwnersAligned)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (native)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
variable {ι E Reader Response : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)

/-- A successful Build ledger entry is covered at the actual annotated callback boundary. The original native history payload is retained independently of its bounded low-level slice. -/
theorem annotation_build_history (session : Nat) (payload : Option (alloc.vec.Vec U8))
    (transcript : List RegistrationNativeInterface.Entry) (historyPayload : Option Pqxdh.Bytes)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceEntryCoverage transcript before.2 book.1)
    (result : (Option PqxdhServerRegistrationPublication.Response × (EA n mlSource KemSK P × Log n)) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support (((traceSource setup codec route
      (ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper (slotOf true) selectedAccept selected prepared (.inl (.inr (.build session payload))))).run before).run book)) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.build session historyPayload)), result.1.1⟩]) result.1.2.2 result.2.1 := by
  obtain ⟨actual, called, reply, _, log, sameBook⟩ := trace_annotation_supported setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared codec route (slotOf true)
    (.inl (.inr (.build session payload))) before book result reached
  have covered := template_build_trace_coverage setup checks representation before.1.created writer credential view failure allocation
    reserveRegistration reservePeer erased helper selected prepared selectedAccept before.1.entry.parsedAccepts session payload
    transcript historyPayload (before.1.entry, before.2) book.1 (actual.1, actual.2.1)
    (traced_world_free_support setup codec route _ book.1 book.2 actual called) held
  simpa only [reply, log, sameBook] using covered

/-- Successful Finish history is covered by the same actual terminal note/true-install trace, with owner addressing derived from the internal source/physical alignment. -/
theorem annotation_finish_history (index : Nat) (raw : alloc.vec.Vec U8)
    (transcript : List RegistrationNativeInterface.Entry) (historyRaw : Pqxdh.Bytes)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceEntryCoverage transcript before.2 book.1) (aligned : OwnersAligned before.1.entry book.2)
    (result : (Option Pqxdh.Bytes × (EA n mlSource KemSK P × Log n)) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support (((traceSource setup codec route
      (ghostAnnotatedWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper (slotOf true) selectedAccept selected prepared (.inl (.inr (.finish index raw))))).run before).run book)) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.finish index historyRaw)), result.1.1⟩]) result.1.2.2 result.2.1 := by
  obtain ⟨actual, called, reply, _, log, sameBook⟩ := trace_annotation_supported setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared codec route (slotOf true)
    (.inl (.inr (.finish index raw))) before book result reached
  have covered := template_finish_trace_coverage setup checks representation before.1.created writer credential view failure allocation
    reserveRegistration reservePeer erased helper selected prepared selectedAccept before.1.entry.parsedAccepts index raw
    transcript historyRaw (before.1.entry, before.2) book.1 (actual.1, actual.2.1)
    (traced_world_free_support setup codec route _ book.1 book.2 actual called) (aligned.2 index) held
  simpa only [reply, log, sameBook] using covered

/-- Original Build lowering preserves its exact native-history success witness, including bounded-slice conversion and oversize refusal. -/
theorem step_build_history (session : Nat) (payload : Option Pqxdh.Bytes)
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceEntryCoverage transcript before.2 book.1)
    (result : (Option PqxdhServerRegistrationPublication.Response × (EA n mlSource KemSK P × Log n)) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support (((traceSource setup codec route
      (ghostStepWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper (slotOf true) selectedAccept selected prepared ⟨.build session payload, trivial⟩)).run before).run book)) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.build session payload)), result.1.1⟩]) result.1.2.2 result.2.1 := by
  cases payload with
  | none =>
    simp only [ghostStepWith, RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at reached
    exact annotation_build_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route session none transcript none before book held result reached
  | some bytes =>
    by_cases fits : bytes.length ≤ Usize.max
    · simp only [ghostStepWith, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at reached
      exact annotation_build_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper selectedAccept selected prepared codec route session (some (RegistrationNativePlatformPublicAdapterSendRepresentability.slice bytes fits))
        transcript (some bytes) before book held result reached
    · simp only [ghostStepWith, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits, simulateQ_pure] at reached
      subst result
      apply trace_entry_coverage_append transcript _ before.2 book.1 held
      exact build_entry_trace_grant session (some bytes) none before.2 book.1 (by intro response impossible; cases impossible)

/-- Original Finish lowering retains its exact native history bytes; an oversize refusal cannot create a successful Finish entry. -/
theorem step_finish_history (index : Nat) (raw : Pqxdh.Bytes) (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceEntryCoverage transcript before.2 book.1) (aligned : OwnersAligned before.1.entry book.2)
    (result : (Option Pqxdh.Bytes × (EA n mlSource KemSK P × Log n)) ×
      ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support (((traceSource setup codec route
      (ghostStepWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper (slotOf true) selectedAccept selected prepared ⟨.finish index raw, trivial⟩)).run before).run book)) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.finish index raw)), result.1.1⟩]) result.1.2.2 result.2.1 := by
  by_cases fits : raw.length ≤ Usize.max
  · simp only [ghostStepWith, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_left fits,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at reached
    exact annotation_finish_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route index (RegistrationNativePlatformPublicAdapterSendRepresentability.slice raw fits)
      transcript raw before book held aligned result reached
  · simp only [ghostStepWith, RegistrationNativePlatformPublicAdapterLedgerCompile.lower, dite_eq_right fits, simulateQ_pure] at reached
    subst result
    apply trace_entry_coverage_append transcript _ before.2 book.1 held
    exact finish_entry_trace_grant index raw (.ok none) before.2 book.1 (by intro bytes impossible; cases impossible)


omit primitive in
/-- The internal joint invariant uses only actual successful native entries and actual source/physical owner alignment. It is initialized and discharged inside the client proof. -/
def TraceHistoryInv (transcript : List RegistrationNativeInterface.Entry)
    (source : EA n mlSource KemSK P × Log n)
    (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n) : Prop :=
  TraceEntryCoverage transcript source.2 book.1 ∧ OwnersAligned source.1.entry book.2

/-- Every original environment command appends its exact native ledger entry while retaining the actual witness/owner invariant. Build and Finish use their supported source successes, all other commands add no install obligation. -/
theorem step_history_invariant (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support (((traceSource setup codec route
      (ghostStepWith setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper (slotOf true) selectedAccept selected prepared command)).run before).run book)) :
    TraceHistoryInv (transcript ++ [⟨.inl (.inr command.val), result.1.1⟩]) result.1.2 result.2 := by
  have prior := trace_step_invariant setup checks representation writer credential view failure allocation reserveRegistration reservePeer
    erased helper selectedAccept selected prepared codec route (slotOf true) command transcript before book held.1 held.2 result reached
  refine ⟨?_, prior.2⟩
  rcases command with ⟨command, environment⟩
  cases command with
  | build session payload =>
    exact step_build_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route session payload transcript before book held.1 result reached
  | finish index raw =>
    exact step_finish_history setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared codec route index raw transcript before book held.1 held.2 result reached
  | create edPin mlPin keyId | bundle index | accept raw | hmac key message =>
    apply trace_entry_coverage_append transcript _ result.1.2.2 result.2.1 prior.1
    exact other_entry_trace_grant _ _ _ _ (by intros; intro same; cases same) (by intros; intro same; cases same)
  | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw =>
    exact False.elim environment

end History

section Frames
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA OwnersAligned)
variable {ι Reader Response A : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)

/-- The actual closed uniform computation retains physical owner length. It keeps its entire return and actual reached World, including every accounting increment. -/
theorem traced_coins_owner_length (work : ProbComp A)
    (slots : Handle → Option (Slot n)) (world : PqxdhRecordLiftWorld.State n)
    (result : A × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (simulateQ PqxdhRecordLiftInterface.coinLift work)).run (slots, world))) :
    result.2.2.owners.length = world.owners.length := by
  have sourceEq : simulateQ effectLift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n) work) =
      simulateQ PqxdhRecordLiftInterface.coinLift work := by
    rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, ← QueryImpl.simulateQ_compose]
    rfl
  rw [← sourceEq] at reached
  exact traced_env_owner_length setup codec route _
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coins_frozen work) slots world result reached

/-- A closed public reservation changes only the actual platform state and preserves the successful-history and owner invariant under the genuine World coins. -/
theorem trace_closed_history (work : StateT (EA n mlSource KemSK P × Log n) ProbComp A)
    (frame : ∀ before result, result ∈ support (work.run before) →
      ∃ platform, result.2 = ({before.1 with entry := {before.1.entry with platform := platform}}, before.2))
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book)
    (result : (A × (EA n mlSource KemSK P × Log n)) × ((Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n))
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      (simulateQ PqxdhRecordLiftInterface.coinLift (work.run before))).run book)) :
    TraceHistoryInv transcript result.1.2 result.2 := by
  have original := count_support_simulate PqxdhRecordLiftInterface.coinLift _
    (slot_trace_value_support _ book.1 (result.1, result.2.1)
      (traced_world_free_support setup codec route _ book.1 book.2 result reached))
  obtain ⟨platform, same⟩ := frame before result.1 original
  have length := traced_coins_owner_length setup codec route _ book.1 book.2 result reached
  constructor
  · rw [same]
    exact trace_entry_coverage_grows transcript before.2 before.2 book.1 result.2.1 (by intros; assumption)
      (fun handle present => traced_world_presence setup codec route _ book.1 book.2 handle present result reached) held.1
  · rw [same]
    exact ⟨held.2.1.trans length.symm, held.2.2⟩

/-- The real post-send public gate preserves the same internal invariant through absent output, refusal and success, with the original reached platform and World. -/
theorem trace_gate_history {Failure : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (size : A → Nat) (output : Option A) (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((RegistrationNativePlatformGatedRecordInterface.closed
        (RegistrationNativePlatformOrdinaryGate.gate (ghostReserve reserveFrame) size output)).run before)).run book)) :
    TraceHistoryInv transcript result.1.2 result.2 := by
  exact trace_closed_history setup codec route _ (fun state outcome called => gate_state reserveFrame size output state outcome called)
    transcript before book held result reached

/-- Every original post-native gate preserves the invariant. Only sends reserve; all other query constructors return their original reply without any source or World transition. -/
theorem trace_native_post_history {Failure : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query)
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.post (ghostReserve reserveFrame) query reply).run before)).run book)) :
    TraceHistoryInv transcript result.1.2 result.2 := by
  cases query with
  | inl coin =>
    simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at reached
    subst result
    exact held
  | inr command =>
    cases command with
    | serverSend keyId plaintext | beaconSend index plaintext =>
      exact trace_gate_history setup codec route reserveFrame (fun value : RawCtxSourceSend.Encrypted => value.ciphertext.length)
        reply transcript before book held result reached
    | create edPin mlPin keyId | bundle index | accept raw | build session payload | finish index raw | hmac key message | hash bytes | serverRaw raw | beaconRaw index raw =>
      simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at reached
      subst result
      exact held


/-- Lifting an original World computation leaves the source/log untouched and preserves earlier installation witnesses. Only the actual physical owner-length fact is used locally. -/
theorem trace_lift_world_history (work : OracleComp (WorldSpec n) A)
    (ownerLength : ∀ slots world result, result ∈ support ((simulateQ (tracedWorld setup codec route) work).run (slots, world)) →
      result.2.2.owners.length = world.owners.length)
    (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((StateT.lift work : StateT (EA n mlSource KemSK P × Log n) (OracleComp (WorldSpec n)) A).run before)).run book)) :
    TraceHistoryInv transcript result.1.2 result.2 := by
  simp only [StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  refine ⟨trace_entry_coverage_grows transcript before.2 before.2 book.1 actual.2.1 (by intros; assumption)
    (fun handle present => traced_world_presence setup codec route work book.1 book.2 handle present actual called) held.1, ?_⟩
  exact ⟨held.2.1.trans (ownerLength book.1 book.2 actual called).symm, held.2.2⟩

/-- The actual native query before its send gate preserves the same internal invariant. Environment leaves use the original command theorem; direct records, hash and coins retain physical owner length. -/
theorem trace_native_before_history (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (each : ∀ command transcript before book, TraceHistoryInv transcript before book → ∀ result ∈ support
      (((traceSource setup codec route (env.step command)).run before).run book),
      TraceHistoryInv transcript result.1.2 result.2)
    (query : RegistrationNativeInterface.Spec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((RegistrationNativeEntropyWorld.native env query).run before)).run book)) :
    TraceHistoryInv transcript result.1.2 result.2 := by
  cases query with
  | inl coin =>
    apply trace_lift_world_history setup codec route _ _ transcript before book held result reached
    intro slots world outcome called
    exact traced_coins_owner_length setup codec route (OracleComp.lift (unifSpec.query coin)) slots world outcome
      (by simpa only [simulateQ_spec_query] using called)
  | inr command =>
    cases command with
    | serverSend keyId plaintext =>
      apply trace_lift_world_history setup codec route _ _ transcript before book held result reached
      intro slots world outcome called
      exact traced_record_owner_length setup codec route (.inl (.inl (plaintext, keyId))) slots world outcome
        (by simpa only [simulateQ_spec_query] using called)
    | serverRaw raw =>
      apply trace_lift_world_history setup codec route _ _ transcript before book held result reached
      intro slots world outcome called
      exact traced_record_owner_length setup codec route (.inl (.inr raw)) slots world outcome
        (by simpa only [simulateQ_spec_query] using called)
    | beaconSend index plaintext =>
      apply trace_lift_world_history setup codec route _ _ transcript before book held result reached
      intro slots world outcome called
      exact traced_record_owner_length setup codec route (.inr (index, .inl plaintext)) slots world outcome
        (by simpa only [simulateQ_spec_query] using called)
    | beaconRaw index raw =>
      apply trace_lift_world_history setup codec route _ _ transcript before book held result reached
      intro slots world outcome called
      exact traced_record_owner_length setup codec route (.inr (index, .inr raw)) slots world outcome
        (by simpa only [simulateQ_spec_query] using called)
    | hash bytes =>
      apply trace_lift_world_history setup codec route _ _ transcript before book held result reached
      intro slots world outcome called
      refine traced_env_owner_length setup codec route
        (OracleComp.lift ((PqxdhRecordLiftInterface.EnvEffects n).query (.inr (.hash bytes)))) ?_ slots world outcome ?_
      · rw [allQueriesSatisfy_query_iff]
        rfl
      · simpa only [simulateQ_spec_query] using called
    | create edPin mlPin keyId => exact each ⟨.create edPin mlPin keyId, trivial⟩ transcript before book held result reached
    | bundle index => exact each ⟨.bundle index, trivial⟩ transcript before book held result reached
    | accept raw => exact each ⟨.accept raw, trivial⟩ transcript before book held result reached
    | build session payload => exact each ⟨.build session payload, trivial⟩ transcript before book held result reached
    | finish index raw => exact each ⟨.finish index raw, trivial⟩ transcript before book held result reached
    | hmac key message => exact each ⟨.hmac key message, trivial⟩ transcript before book held result reached


/-- The complete original gated native query preserves every earlier successful entry witness and owner alignment. Both the native action and all public send-gate outcomes retain their actual reached World. -/
theorem trace_native_preserves_history {Failure : Type}
    (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (each : ∀ command transcript before book, TraceHistoryInv transcript before book → ∀ result ∈ support
      (((traceSource setup codec route (env.step command)).run before).run book),
      TraceHistoryInv transcript result.1.2 result.2)
    (query : RegistrationNativeInterface.Spec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (before : EA n mlSource KemSK P × Log n) (book : (Handle → Option (Slot n)) × PqxdhRecordLiftWorld.State n)
    (held : TraceHistoryInv transcript before book) (result)
    (reached : result ∈ support ((simulateQ (tracedWorld setup codec route)
      ((RegistrationNativePlatformGatedNativeEntropy.native env (ghostReserve reserveFrame) query).run before)).run book)) :
    TraceHistoryInv transcript result.1.2 result.2 := by
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, StateT.run_bind, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at reached
  obtain ⟨middle, first, later⟩ := reached
  exact trace_native_post_history setup codec route reserveFrame query middle.1.1 transcript middle.1.2 middle.2
    (trace_native_before_history setup codec route env each query transcript before book held middle first) result later

end Frames

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_build_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_build_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_build_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_build_trace_coverage]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_finish_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_finish_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_finish_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.template_finish_trace_coverage]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_build_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_build_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_build_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_build_history]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_finish_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_finish_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_finish_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotation_finish_history]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceHistoryInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceHistoryInv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceHistoryInv excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_history_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_history_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_history_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_step_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_coins_owner_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_coins_owner_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_coins_owner_length includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_env_owner_length]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_closed_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_closed_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_closed_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_coins_owner_length]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_gate_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_gate_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_gate_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gate_state]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_post_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_post_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_post_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_gate_history]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_lift_world_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_lift_world_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_lift_world_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_world_presence]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_before_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_before_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_before_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.traced_record_owner_length]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_preserves_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_preserves_history

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_preserves_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_native_post_history]

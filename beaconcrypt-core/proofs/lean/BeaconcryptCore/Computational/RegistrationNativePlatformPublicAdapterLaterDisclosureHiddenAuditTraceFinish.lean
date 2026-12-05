-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditTraceServer

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The terminal original Finish callback produces an actual successful-entry log/trace witness. Early failed notes remain unrestricted; successful public replies force the actual hidden installation gate. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf readySlot postTail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P ι : Type} {base : OracleSpec ι}

private theorem trace_map_run {A B : Type} (work : OracleComp (WorldSpec n) A)
    (f : A → B) (slots : Handle → Option (Slot n)) :
    (slotTrace (f <$> work)).run slots = (fun result => (f result.1, result.2)) <$> (slotTrace work).run slots := by
  simp only [slotTrace, simulateQ_map, StateT.run_map]

private theorem traced_env_support {A : Type}
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n A)
    (slots : Handle → Option (Slot n)) (result : A × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift work)).run slots)) : result.1 ∈ support work := by
  apply count_support_simulate effectLift work
  exact slot_trace_value_support _ slots result reached

private theorem trace_bind_run {A B : Type} (work : OracleComp (WorldSpec n) A)
    (next : A → OracleComp (WorldSpec n) B) (slots : Handle → Option (Slot n)) :
    (slotTrace (work >>= next)).run slots = ((slotTrace work).run slots >>= fun result =>
      (slotTrace (next result.1)).run result.2) := by
  simp only [slotTrace, simulateQ_bind, StateT.run_bind]

section Finish
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)

/-- The actual terminal ready callback provides a saved log witness and its conditional true-install trace bit. The owner-address equality is a local source invariant, internally owed for initialized runs. -/
theorem finish_terminal_trace_witness
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (address : owner.worldOwner = index) (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n)) (result : (RustM (Option Pqxdh.Bytes) × (State n mlSource KemSK P × Log n)) ×
      (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostFinishHandlerWith (slotOf true) hmac old setup wire index packet
        (.inr (owner, oneTime, .inr ready))).run before))).run slots))
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    TraceWitness (.owner index) result.1.2.2 result.2 := by
  have sourceEq : (ghostFinishHandlerWith (slotOf true) hmac old setup wire index packet
      (.inr (owner, oneTime, .inr ready))).run before =
      (fun result => (result.1, (leave tailLens before.1 result.2,
        finishNote index before.1 (.inr (owner, oneTime, .inr ready)) before.2))) <$>
        (postTail (readySlot (slotOf true) before.1 ready) setup wire index owner ready
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.1.entries ready)).run
            (tail before.1) := by
    simp only [ghostFinishHandlerWith, tap, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, Functor.map_map]
  rw [sourceEq] at reached
  rw [simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨posted, called, rfl⟩ := reached
  have direct := traced_env_support _ slots posted called
  have completed : ∃ value, ready = .ok (some value) := by
    by_contra absent
    have incomplete : ∀ value, ready ≠ .ok (some value) := fun value same => absent ⟨value, same⟩
    exact (post_owner (readySlot (slotOf true) before.1 ready) setup wire index owner ready _ (tail before.1)
      posted.1 direct).2 incomplete application successful
  obtain ⟨completed, rfl⟩ := completed
  refine ⟨⟨.owner index, completed.reference, slotOf true before.1 completed.reference⟩, ?_, rfl, ?_⟩
  · simp only [finishNote, List.mem_cons, true_or]
  · intro saved
    cases assigned : slotOf true before.1 completed.reference with
    | none => simp only [assigned, Option.isSome_none, Bool.false_eq_true] at saved
    | some slot =>
      simp only [readySlot, assigned] at called
      have present := beacon_post_trace_success setup wire index owner (.ok (some completed)) _ slot
        (tail before.1) slots posted called application successful
      simpa only [address] using present

/-- Actual preparation either returns a non-success terminal reply or the same captured stored owner at the requested public index. The address fact is a local initialized-source invariant. -/
theorem finish_prepare_trace_cases (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n))
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared mlSource ×
      (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostFinishHandlerWith (slotOf true) hmac old setup wire index packet (.inl ())).run before))).run slots))
    (addresses : ∀ owner, before.1.beacons[index]? = some owner → owner.worldOwner = index) :
    (∃ value, result.1.1 = .finished value ∧ ∀ bytes, value ≠ .ok (some bytes)) ∨
      ∃ owner oneTime checked, result.1.1 = .authenticated owner oneTime checked ∧ owner.worldOwner = index := by
  have sourceEq : (ghostFinishHandlerWith (slotOf true) hmac old setup wire index packet (.inl ())).run before =
      (fun result => (result.1, (leave tailLens before.1 result.2, before.2))) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet).run (tail before.1) := by
    simp only [ghostFinishHandlerWith, tap, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
      StateT.run, finishNote, Functor.map_map]
  rw [sourceEq, simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨prepared, called, rfl⟩ := reached
  have direct := traced_env_support _ slots prepared called
  rcases (prepare_owner setup index packet (tail before.1) prepared.1 direct).2 with finished | authenticated
  · exact .inl finished
  · obtain ⟨owner, oneTime, checked, same, _, _⟩ := authenticated
    refine .inr ⟨owner, oneTime, checked, same, ?_⟩
    exact addresses owner ((beacon_prepare_admission setup index packet (tail before.1) prepared.1 direct owner oneTime checked same).1)

/-- The complete original decorated hidden Finish provides a successful log/trace witness. Preparation, driver control flow, all failures/refusals and the early terminal note are preserved verbatim; no driver freshness or arrival-order premise is required. -/
theorem ghost_finish_trace_witness (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n))
    (result : (RustM (Option Pqxdh.Bytes) × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostFinishWith (slotOf true) hmac old setup wire index packet).run before))).run slots))
    (addresses : ∀ owner, before.1.beacons[index]? = some owner → owner.worldOwner = index)
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    TraceWitness (.owner index) result.1.2.2 result.2 := by
  unfold ghostFinishWith at reached
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run,
    simulateQ_bind, trace_bind_run] at reached
  obtain ⟨prepared, preparedRun, rest⟩ := OracleComp.mem_support_bind_peel _ _ reached
  rcases finish_prepare_trace_cases setup hmac old wire index packet before slots prepared preparedRun addresses with
    finished | authenticated
  · obtain ⟨value, same, refused⟩ := finished
    rw [same] at rest
    simp only [simulateQ_pure, slotTrace, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at rest
    cases rest
    exact False.elim (refused application successful)
  · obtain ⟨owner, oneTime, checked, same, address⟩ := authenticated
    rw [same] at rest
    rw [simulateQ_bind, trace_bind_run] at rest
    obtain ⟨middle, _, terminal⟩ := OracleComp.mem_support_bind_peel _ _ rest
    exact finish_terminal_trace_witness setup hmac old wire index packet owner oneTime
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion middle.1.1)
      address middle.1.2 middle.2 result terminal application successful

/-- Complete Finish retains every earlier successful witness: notes only prepend and actual installation trace presence never decreases. -/
theorem ghost_finish_preserves_trace_coverage (transcript : List RegistrationNativeInterface.Entry)
    (before : State n mlSource KemSK P × Log n) (slots : Handle → Option (Slot n))
    (result : (RustM (Option Pqxdh.Bytes) × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostFinishWith (slotOf true) hmac old setup wire index packet).run before))).run slots))
    (held : TraceEntryCoverage transcript before.2 slots) :
    TraceEntryCoverage transcript result.1.2.2 result.2 := by
  have direct := traced_env_support _ slots result reached
  apply trace_entry_coverage_grows transcript before.2 result.1.2.2 slots result.2 _ _ held
  · exact ghost_finish_with_log_grows (slotOf true) hmac old setup wire index packet before result.1 direct
  · intro handle present
    exact slot_trace_persists _ slots handle present result reached

/-- The successful-entry invariant also holds after the original raw-reply map of the same Finish execution. -/
theorem ghost_raw_finish_trace_witness (before : State n mlSource KemSK P × Log n)
    (slots : Handle → Option (Slot n))
    (result : (Option Pqxdh.Bytes × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((RegistrationNativeRawAdapter.resultOption <$> ghostFinishWith (slotOf true) hmac old setup wire index packet).run before))).run slots))
    (addresses : ∀ owner, before.1.beacons[index]? = some owner → owner.worldOwner = index)
    (application : Pqxdh.Bytes) (successful : result.1.1 = some application) :
    TraceWitness (.owner index) result.1.2.2 result.2 := by
  rw [StateT.run_map, simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have success : actual.1.1 = .ok (some application) := by
    cases replyEq : actual.1.1 with
    | fail error | div => simp only [RegistrationNativeRawAdapter.resultOption, replyEq, reduceCtorEq] at successful
    | ok returned =>
      cases returned with
      | none => simp only [RegistrationNativeRawAdapter.resultOption, replyEq, reduceCtorEq] at successful
      | some bytes =>
        simp only [RegistrationNativeRawAdapter.resultOption, replyEq, Option.some.injEq] at successful
        subst application
        rfl
  exact ghost_finish_trace_witness setup hmac old wire index packet before slots actual called addresses application success

end Finish

/-- The one actual Finish transcript entry asks only for a witness when its original raw reply is successful. -/
theorem finish_entry_trace_grant (index : Nat) (raw : Pqxdh.Bytes) (reply : RustM (Option Pqxdh.Bytes))
    (log : Log n) (slots : Handle → Option (Slot n))
    (covered : ∀ bytes, reply = .ok (some bytes) → TraceWitness (.owner index) log slots) :
    TraceEntryGrant (⟨.inl (.inr (.finish index raw)), RegistrationNativeRawAdapter.resultOption reply⟩ : RegistrationNativeInterface.Entry)
      log slots := by
  constructor
  · intro session payload response same
    have query := congrArg (fun entry : RegistrationNativeInterface.Entry => entry.1) same
    cases query
  · intro owner packet bytes same
    have query := congrArg (fun entry : RegistrationNativeInterface.Entry => entry.1) same
    simp only [Sum.inl.injEq, Sum.inr.injEq, RegistrationNativeInterface.Command.finish.injEq] at query
    rcases query with ⟨sameOwner, sameRaw⟩
    subst owner
    subst packet
    have value : RegistrationNativeRawAdapter.resultOption reply = some bytes := by
      simpa only [RegistrationNativeInterface.Entry.mk.injEq, heq_eq_eq, true_and] using same
    apply covered bytes
    cases reply with
    | fail error | div => cases value
    | ok reply =>
      cases reply with
      | none => cases value
      | some output =>
        cases value
        rfl

section NativeFinish
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)

/-- The complete original decorated Finish preserves every prior successful native entry and supplies the actual current entry's witness. The local owner address is derived internally by actual owner alignment. -/
theorem ghost_finish_history_trace_coverage (transcript : List RegistrationNativeInterface.Entry) (raw : Pqxdh.Bytes)
    (before : State n mlSource KemSK P × Log n) (slots : Handle → Option (Slot n))
    (result : (RustM (Option Pqxdh.Bytes) × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((ghostFinishWith (slotOf true) hmac old setup wire index packet).run before))).run slots))
    (addresses : ∀ owner, before.1.beacons[index]? = some owner → owner.worldOwner = index)
    (held : TraceEntryCoverage transcript before.2 slots) :
    TraceEntryCoverage
      (transcript ++ [⟨.inl (.inr (.finish index raw)), RegistrationNativeRawAdapter.resultOption result.1.1⟩])
      result.1.2.2 result.2 := by
  apply trace_entry_coverage_append
  · exact ghost_finish_preserves_trace_coverage setup hmac old wire index packet transcript before slots result reached held
  · exact finish_entry_trace_grant index raw result.1.1 result.1.2.2 result.2
      (fun bytes successful => ghost_finish_trace_witness setup hmac old wire index packet before slots result reached addresses bytes successful)

/-- The actual native raw Finish reply preserves successful-history trace coverage after its original resultOption map. -/
theorem ghost_raw_finish_history_trace_coverage (transcript : List RegistrationNativeInterface.Entry) (raw : Pqxdh.Bytes)
    (before : State n mlSource KemSK P × Log n) (slots : Handle → Option (Slot n))
    (result : (Option Pqxdh.Bytes × (State n mlSource KemSK P × Log n)) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ effectLift
      ((RegistrationNativeRawAdapter.resultOption <$> ghostFinishWith (slotOf true) hmac old setup wire index packet).run before))).run slots))
    (addresses : ∀ owner, before.1.beacons[index]? = some owner → owner.worldOwner = index)
    (held : TraceEntryCoverage transcript before.2 slots) :
    TraceEntryCoverage (transcript ++ [⟨.inl (.inr (.finish index raw)), result.1.1⟩]) result.1.2.2 result.2 := by
  rw [StateT.run_map, simulateQ_map, trace_map_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact ghost_finish_history_trace_coverage setup hmac old wire index packet transcript raw before slots actual called addresses held

end NativeFinish
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_terminal_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_terminal_trace_witness

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_terminal_trace_witness includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_trace_success]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_prepare_trace_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_prepare_trace_cases

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_prepare_trace_cases includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_admission]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_trace_witness

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_trace_witness includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_terminal_trace_witness]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_preserves_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_preserves_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_preserves_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_with_log_grows]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_finish_trace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_finish_trace_witness

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_finish_trace_witness includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_trace_witness]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_entry_trace_grant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_entry_trace_grant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_entry_trace_grant excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_history_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_history_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_history_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_entry_trace_grant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_finish_history_trace_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_finish_history_trace_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_raw_finish_history_trace_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_history_trace_coverage]

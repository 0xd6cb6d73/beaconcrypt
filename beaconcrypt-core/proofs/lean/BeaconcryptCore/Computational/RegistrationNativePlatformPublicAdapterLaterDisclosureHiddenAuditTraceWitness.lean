-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditDecoratedEquality

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Successful source entries retain a witness in the actual log and, when that witness has a saved slot, in the actual true-install trace. Failed early owner notes require no presence assertion. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot WorldSpec)
open PqxdhDeploymentInterface (Handle)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open Classical
variable {n : Nat}

/-- Internal evidence for one successful public source handle. The saved log entry is retained verbatim; only its slot-presence implication is needed. -/
def TraceWitness (handle : Handle) (log : Log n) (slots : Handle → Option (Slot n)) : Prop :=
  ∃ install ∈ log, install.handle = handle ∧ (install.slot.isSome = true → (slots handle).isSome = true)

/-- The unary native-history invariant records only successful Build/Finish entries, not arbitrary pre-install Finish notes. -/
def TraceEntryCoverage (transcript : List RegistrationNativeInterface.Entry)
    (log : Log n) (slots : Handle → Option (Slot n)) : Prop :=
  (∀ session payload response, BuildEntry transcript session payload response → TraceWitness (.peer response.keyId) log slots) ∧
    ∀ index owner raw, FinishEntry transcript index owner raw → TraceWitness (.owner owner) log slots

/-- Prepending notes or extending the true-install trace retains an existing successful witness without changing its saved slot. -/
theorem trace_witness_grows (handle : Handle) (before after : Log n)
    (first second : Handle → Option (Slot n))
    (logs : ∀ install ∈ before, install ∈ after)
    (presence : ∀ h, (first h).isSome = true → (second h).isSome = true)
    (held : TraceWitness handle before first) : TraceWitness handle after second := by
  obtain ⟨install, member, same, covered⟩ := held
  exact ⟨install, logs install member, same, fun assigned => presence handle (covered assigned)⟩

/-- Successful history coverage starts empty, independently of any private World seed state. -/
theorem trace_entry_coverage_empty (slots : Handle → Option (Slot n)) : TraceEntryCoverage [] [] slots := by
  constructor
  · intro session payload response entry
    exact False.elim (List.not_mem_nil (α := RegistrationNativeInterface.Entry) entry)
  · intro index owner raw entry
    exact False.elim (Nat.not_lt_zero index (finishEntry_lt _ _ _ _ entry))

/-- At the final cut, a successful witness and actual log uniqueness turn computed Ghost presence into physical trace presence. Anchoring is a local relation supplied internally on actual runs. -/
theorem trace_witness_present {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
    (finalState : EA n mlSource KemSK P) (log : Log n) (slots : Handle → Option (Slot n)) (handle : Handle)
    (witness : TraceWitness handle log slots)
    (unique : ∀ first ∈ log, ∀ second ∈ log, first.handle = handle → second.handle = handle → first = second)
    (anchored : ∀ install ∈ log,
      install.slot = RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true finalState.entry install.key)
    (present : (ghostSlots finalState log handle).isSome = true) : (slots handle).isSome = true := by
  obtain ⟨install, member, same, covered⟩ := witness
  cases found : log.find? (fun entry => decide (entry.handle = handle)) with
  | none => simp only [ghostSlots, found, Option.isSome_none, Bool.false_eq_true] at present
  | some latest =>
    have latestMember := List.mem_of_find?_eq_some found
    have latestHandle : latest.handle = handle := by
      simpa only [decide_eq_true_eq] using List.find?_some found
    have equal := unique install member latest latestMember same latestHandle
    subst latest
    apply covered
    simpa only [ghostSlots, found, ← anchored install member] using present

/-- The trace adds no supported client return: erasing it is the literal original World program. -/
theorem slot_trace_value_support {A : Type} (work : OracleComp (WorldSpec n) A)
    (slots : Handle → Option (Slot n)) (result : A × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace work).run slots)) : result.1 ∈ support work := by
  rw [← slot_trace_erase work slots, support_map]
  exact ⟨result, reached, rfl⟩

private theorem trace_query_bind {A : Type} (query : (WorldSpec n).Domain)
    (next : (WorldSpec n).Range query → OracleComp (WorldSpec n) A) (slots : Handle → Option (Slot n)) :
    (slotTrace (OracleComp.lift ((WorldSpec n).query query) >>= next)).run slots =
      (OracleComp.lift ((WorldSpec n).query query) >>= fun reply =>
        (slotTrace (next reply)).run (slotUpdate query reply slots)) := by
  have expand : (slotTrace (OracleComp.lift ((WorldSpec n).query query) >>= next)).run slots =
      ((slotTrace (OracleComp.lift ((WorldSpec n).query query))).run slots >>= fun result =>
        (slotTrace (next result.1)).run result.2) := by
    simp only [slotTrace, simulateQ_bind, StateT.run_bind]
  have head : (slotTrace (OracleComp.lift ((WorldSpec n).query query))).run slots = (do
      let reply ← OracleComp.lift ((WorldSpec n).query query)
      pure (reply, slotUpdate query reply slots)) := rfl
  rw [expand, head]
  simp only [bind_assoc, pure_bind]

/-- A successful Server installation source branch internally forces its actual hidden-install reply to true, after which every adaptive suffix preserves presence. -/
theorem trace_hidden_server_success {A : Type} (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (slot : Slot n) (next : Bool → OracleComp (WorldSpec n) A) (successful : A → Prop)
    (falseReply : ∀ result ∈ support (next false), ¬successful result)
    (slots : Handle → Option (Slot n)) (result : A × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (do
      let installed : Bool ← OracleComp.lift ((WorldSpec n).query (.inr (.inl (.inr (.installServer keyId binding (.hidden slot))))))
      next installed)).run slots)) (success : successful result.1) :
    (result.2 (.peer keyId)).isSome = true := by
  rw [trace_query_bind] at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨installed, _, suffix⟩ := reached
  cases installed with
  | false => exact False.elim (falseReply result.1 (slot_trace_value_support _ _ result suffix) success)
  | true =>
    apply slot_trace_persists (next true) _ (.peer keyId) _ result suffix
    simp only [slotUpdate, ↓reduceIte, Option.isSome_some]

/-- The same true-reply witness works for Beacon, with arbitrary arrival order and no phase/getter assumption. -/
theorem trace_hidden_beacon_success {A : Type} (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (slot : Slot n) (next : Bool → OracleComp (WorldSpec n) A) (successful : A → Prop)
    (falseReply : ∀ result ∈ support (next false), ¬successful result)
    (slots : Handle → Option (Slot n)) (result : A × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (do
      let installed : Bool ← OracleComp.lift ((WorldSpec n).query (.inr (.inl (.inr (.installBeacon owner shell (.hidden slot))))))
      next installed)).run slots)) (success : successful result.1) :
    (result.2 (.owner owner)).isSome = true := by
  rw [trace_query_bind] at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨installed, _, suffix⟩ := reached
  cases installed with
  | false => exact False.elim (falseReply result.1 (slot_trace_value_support _ _ result suffix) success)
  | true =>
    apply slot_trace_persists (next true) _ (.owner owner) _ result suffix
    simp only [slotUpdate, ↓reduceIte, Option.isSome_some]

/-- Actual slot-parameterized Finish callbacks only prepend original early notes. An arbitrary old callback or later failure never removes an earlier successful witness. -/
theorem ghost_finish_with_log_grows {mlSource : RegistrationNativeMldsa.Source} {KemSK P ι : Type} {base : OracleSpec ι}
    (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P →
      RegistrationNativeSecretWord.Key → Option (Slot n))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P × Log n)
    (result : RustM (Option Pqxdh.Bytes) × (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P × Log n))
    (reached : result ∈ support ((ghostFinishWith hide hmac old setup wire index packet).run before)) :
    ∀ install ∈ before.2, install ∈ result.2.2 := by
  refine OracleComp.simulateQ_run_preserves_inv_of_query _
    (fun current => ∀ install ∈ before.2, install ∈ current.2) ?_ _ before (fun _ member => member) result reached
  intro query current held next called
  obtain ⟨actual, _, rfl⟩ := tap_support _ _ current next called
  intro install member
  simp only [finishNote]
  split
  · exact List.mem_cons_of_mem _ (held install member)
  · exact held install member

/-- The actual routed Beacon install normal form supplies its own true-reply witness on successful return. This works under arbitrary original World replies, including refusals. -/
theorem beacon_install_trace_success {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (completed : registration.CompletedBeacon)
    (slot : Slot n) (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (slots : Handle → Option (Slot n))
    (result : (RustM (Option Pqxdh.Bytes) × RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ×
      (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend (some slot)
        (RegistrationNativePlatformBeaconFinish.install index owner completed)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet index owner completed)).run before))).run slots))
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    (result.2 (.owner owner.worldOwner)).isSome = true := by
  rw [beacon_install_world] at reached
  simp only [simulateQ_bind, simulateQ_spec_query,
    PqxdhRecordLiftInterface.effectLift, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute] at reached
  apply trace_hidden_beacon_success owner.worldOwner
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ slot _
    (fun value => value.1 = .ok (some application)) _ slots result reached successful
  intro value supported
  simp only [Bool.false_eq_true, reduceIte, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨reply, _, rfl⟩ := supported
  intro impossible
  cases impossible

/-- Actual successful hidden Server insertion creates trace presence at the SAME key identifier in its returned publication. The actual begin/request/finish gates are resolved internally. -/
theorem server_install_trace_success {Encoded : Type} (control : pqxdh.ServerState) (slot : Slot n)
    (published : registration.PublishedServerResponse Encoded) (slots : Handle → Option (Slot n))
    (result : RustM (RegistrationHiddenInstall.Result Encoded) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      (RegistrationHiddenInstall.install control slot published))).run slots))
    (reply : peer.PublishedPeer Encoded) (successful : result.1 = .ok (.Ok reply)) :
    (result.2 (.peer reply.key_id)).isSome = true := by
  unfold RegistrationHiddenInstall.install at reached
  generalize preparedFound : peer.begin_peer_insert control published = prepared at reached
  cases prepared with
  | fail error =>
    change result ∈ support (pure (.fail error, slots) : OracleComp (WorldSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | div =>
    change result ∈ support (pure (.div, slots) : OracleComp (WorldSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | ok prepared =>
    cases prepared with
    | Err previous =>
      change result ∈ support (pure (.ok (.Err previous), slots) : OracleComp (WorldSpec n) _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      cases successful
    | Ok pending =>
      change result ∈ support (do
        let installed : Bool ← OracleComp.lift ((WorldSpec n).query (.inr (.inl (.inr
          (.installServer pending.peer.binding.assigned_key_id
            (PqxdhRecordLiftInterface.PeerBinding.ofSession pending.peer.binding) (.hidden slot))))))
        pure ((if installed then .ok (.Ok ⟨pending.next, pending.peer.binding.assigned_key_id, pending.encoded⟩)
            else .ok (.Err pending.previous)),
          slotUpdate (.inr (.inl (.inr (.installServer pending.peer.binding.assigned_key_id
            (PqxdhRecordLiftInterface.PeerBinding.ofSession pending.peer.binding) (.hidden slot))))) installed slots)) at reached
      obtain ⟨installed, _, found⟩ := OracleComp.mem_support_bind_peel _ _ reached
      simp only [support_pure, Set.mem_singleton_iff] at found
      cases found
      cases installed with
      | false => cases successful
      | true =>
        cases successful
        simp only [slotUpdate, ↓reduceIte, Option.isSome_some]

/-- The complete original Server publication suffix supplies the successful trace witness; Rust failure, divergence and Err cannot fabricate a success. -/
theorem server_after_trace_success {Encoded : Type} (control : pqxdh.ServerState) (slot : Slot n)
    (publication : RustM (RegistrationWorldServerPublication.Result Encoded)) (slots : Handle → Option (Slot n))
    (result : RustM (RegistrationHiddenInstall.Result Encoded) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      (RegistrationHiddenInstall.after control slot publication))).run slots))
    (reply : peer.PublishedPeer Encoded) (successful : result.1 = .ok (.Ok reply)) :
    (result.2 (.peer reply.key_id)).isSome = true := by
  cases publication with
  | fail error =>
    change result ∈ support (pure (.fail error, slots) : OracleComp (WorldSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | div =>
    change result ∈ support (pure (.div, slots) : OracleComp (WorldSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | ok publication =>
    cases publication with
    | Err previous =>
      change result ∈ support (pure (.ok (.Err previous), slots) : OracleComp (WorldSpec n) _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      cases successful
    | Ok published => exact server_install_trace_success control slot published slots result reached reply successful

private theorem trace_bind_run {A B : Type} (work : OracleComp (WorldSpec n) A)
    (next : A → OracleComp (WorldSpec n) B) (slots : Handle → Option (Slot n)) :
    (slotTrace (work >>= next)).run slots = ((slotTrace work).run slots >>= fun result =>
      (slotTrace (next result.1)).run result.2) := by
  simp only [slotTrace, simulateQ_bind, StateT.run_bind]

section BeaconPost
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (runFrontend postTail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (Frontend)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts (bind_quiet pure_quiet abort_quiet)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (opening settle descriptor)
variable {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem trace_frontend_return_value {A B : Type} (slot : Option (Slot n))
    (work : Frontend n KemSK mlSource A) (quiet : Quiet work) (value : B)
    (entry : Tail n mlSource KemSK P) (slots : Handle → Option (Slot n))
    (result : (B × Tail n mlSource KemSK P) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      ((runFrontend slot (work >>= fun _ => pure value) (bind_quiet _ _ quiet (fun _ => pure_quiet value))).run entry))).run slots)) :
    result.1.1 = value := by
  rw [run_frontend_bind slot work (fun _ => pure value) quiet (fun _ => pure_quiet value) entry,
    simulateQ_bind, trace_bind_run] at reached
  obtain ⟨step, _, tail⟩ := OracleComp.mem_support_bind_peel _ _ reached
  simp only [run_frontend_pure, simulateQ_pure, slotTrace, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at tail
  cases tail
  rfl

private theorem beacon_settle_trace_success (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (slot : Slot n)
    (entry : Tail n mlSource KemSK P) (slots : Handle → Option (Slot n))
    (result : (RustM (Option Pqxdh.Bytes) × Tail n mlSource KemSK P) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      ((runFrontend (some slot) (settle index owner opened) (settle_quiet index owner opened)).run entry))).run slots))
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    (result.2 (.owner owner.worldOwner)).isSome = true := by
  cases opened with
  | fail error =>
    have value := trace_frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (abort_quiet owner) (.fail error : RustM (Option Pqxdh.Bytes)) entry slots result reached
    rw [value] at successful
    cases successful
  | div =>
    have value := trace_frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (abort_quiet owner) (.div : RustM (Option Pqxdh.Bytes)) entry slots result reached
    rw [value] at successful
    cases successful
  | ok opened =>
    cases opened with
    | Err error =>
      have value := trace_frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
        (abort_quiet owner) (.ok none : RustM (Option Pqxdh.Bytes)) entry slots result reached
      rw [value] at successful
      cases successful
    | Ok completed => exact beacon_install_trace_success index owner completed slot entry slots result reached application successful

/-- Every successful original hidden Beacon post callback contains an actual true hidden installation at the same owner handle. Earlier opening failure/refusal branches do not satisfy success. -/
theorem beacon_post_trace_success {ι : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) (slot : Slot n)
    (entry : Tail n mlSource KemSK P) (slots : Handle → Option (Slot n))
    (result : (RustM (Option Pqxdh.Bytes) × Tail n mlSource KemSK P) × (Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
      ((postTail (some slot) setup wire index owner ready output).run entry))).run slots))
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    (result.2 (.owner owner.worldOwner)).isSome = true := by
  cases ready with
  | fail error =>
    have value := trace_frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (abort_quiet owner) (.fail error : RustM (Option Pqxdh.Bytes)) entry slots result reached
    rw [value] at successful
    cases successful
  | div =>
    have value := trace_frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
      (abort_quiet owner) (.div : RustM (Option Pqxdh.Bytes)) entry slots result reached
    rw [value] at successful
    cases successful
  | ok ready =>
    cases ready with
    | none =>
      have value := trace_frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
        (abort_quiet owner) (.ok none : RustM (Option Pqxdh.Bytes)) entry slots result reached
      rw [value] at successful
      cases successful
    | some ready =>
      cases output with
      | none =>
        have value := trace_frontend_return_value (some slot) (RegistrationNativeBeaconFrontend.abort owner)
          (abort_quiet owner) (.ok none : RustM (Option Pqxdh.Bytes)) entry slots result reached
        rw [value] at successful
        cases successful
      | some output =>
        change result ∈ support ((slotTrace (simulateQ PqxdhRecordLiftInterface.effectLift
          ((runFrontend (some slot) (opening setup wire (descriptor ready) output >>= settle index owner)
            (bind_quiet _ _ (opening_quiet setup wire (descriptor ready) output) (settle_quiet index owner))).run entry))).run slots) at reached
        rw [run_frontend_bind (some slot) _ _ (opening_quiet setup wire (descriptor ready) output)
          (settle_quiet index owner) entry, simulateQ_bind, trace_bind_run] at reached
        obtain ⟨opened, _, settled⟩ := OracleComp.mem_support_bind_peel _ _ reached
        exact beacon_settle_trace_success index owner opened.1.1 slot opened.1.2 opened.2 result settled application successful

end BeaconPost
/-- Local evidence required only when one actual successful native entry is appended. Other entries introduce no installation obligation. -/
def TraceEntryGrant (entry : RegistrationNativeInterface.Entry)
    (log : Log n) (slots : Handle → Option (Slot n)) : Prop :=
  (∀ session payload response, entry = (⟨.inl (.inr (.build session payload)), some response⟩ : RegistrationNativeInterface.Entry) →
    TraceWitness (.peer response.keyId) log slots) ∧
  ∀ owner raw bytes, entry = (⟨.inl (.inr (.finish owner raw)), some bytes⟩ : RegistrationNativeInterface.Entry) →
    TraceWitness (.owner owner) log slots

/-- The actual ledger append preserves the successful-entry invariant once its one current callback supplies the local trace witness. -/
theorem trace_entry_coverage_append (transcript : List RegistrationNativeInterface.Entry)
    (entry : RegistrationNativeInterface.Entry) (log : Log n) (slots : Handle → Option (Slot n))
    (held : TraceEntryCoverage transcript log slots) (grant : TraceEntryGrant entry log slots) :
    TraceEntryCoverage (transcript ++ [entry]) log slots := by
  constructor
  · intro session payload response built
    rcases List.mem_append.mp built with old | current
    · exact held.1 session payload response old
    · exact grant.1 session payload response (List.mem_singleton.mp current).symm
  · intro index owner raw finished
    rcases finishEntry_append transcript entry index owner raw finished with old | current
    · exact held.2 index owner raw old
    · obtain ⟨_, bytes, same⟩ := current
      exact grant.2 owner raw bytes same

/-- Any log extension and installation-presence extension preserves all earlier successful transcript witnesses. -/
theorem trace_entry_coverage_grows (transcript : List RegistrationNativeInterface.Entry)
    (before after : Log n) (first second : Handle → Option (Slot n))
    (logs : ∀ install ∈ before, install ∈ after)
    (presence : ∀ h, (first h).isSome = true → (second h).isSome = true)
    (held : TraceEntryCoverage transcript before first) : TraceEntryCoverage transcript after second := by
  constructor
  · intro session payload response built
    exact trace_witness_grows _ _ _ _ _ logs presence (held.1 session payload response built)
  · intro index owner raw finished
    exact trace_witness_grows _ _ _ _ _ logs presence (held.2 index owner raw finished)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceWitness

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceWitness excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceEntryCoverage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceEntryCoverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceEntryCoverage excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_grows' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_grows

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_grows excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_empty

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_empty includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_lt]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_present

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_present excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_value_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_value_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_value_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_erase]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_hidden_server_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_hidden_server_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_hidden_server_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_persists]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_hidden_beacon_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_hidden_beacon_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_hidden_beacon_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_persists]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_with_log_grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_with_log_grows

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_finish_with_log_grows includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_trace_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_trace_success excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_trace_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_trace_success]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_trace_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_trace_success

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_trace_success includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_trace_success]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceEntryGrant' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceEntryGrant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.TraceEntryGrant excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_append' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_append

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_append includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_append]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_grows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_grows

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_entry_coverage_grows includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.trace_witness_grows]

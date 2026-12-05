-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding

/-! The successful Server agreement records its own root read at the end of the callback trace. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Spec Root)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead wordTrace)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation agreement_source)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory (ModelState query_history)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (advance advance_prefix)

variable {n : Nat} {I KemSK E P Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
variable (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))

local notation "MState" => ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "AState" => MState × State
local notation "Query" => Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "model" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed
local notation "actual" => RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation model
local notation "trace" => (fun s : AState => Prod.snd (Prod.snd (Prod.fst (Prod.fst s))))

private theorem retained_history (query : (Query).Domain) (before : AState)
    (result : (Query).Range query × AState)
    (called : result ∈ support ((actual query).run before)) :
    trace result.2 = advance (before.1.1.1, before.1.1.2.1) query result.1 (trace before) := by
  exact query_history setup ambient selected pairs publicKey challenge candidate exposed rootService
    query before.1 (result.1, result.2.1)
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported model query before result called).1

private theorem retained_prefix {Value : Type} (work : OracleComp Query Value) (before : AState)
    (result : Value × AState) (called : result ∈ support ((simulateQ actual work).run before)) :
    trace before <+: trace result.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query actual (fun state => trace before <+: trace state)
    ?_ work before (List.prefix_refl _) result called
  intro query current prior reached step
  rw [retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService query current reached step]
  exact prior.trans (advance_prefix (current.1.1.1, current.1.1.2.1) query reached.1 (trace current))

private theorem root_trace (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request)
    (before after : AState) (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (called : (reply, after) ∈ support ((interpretation checks model (.root request, word)).run before)) :
    ∃ entry : WordRead (Native (n := n) (source := source) (P := P)) KemSK,
      trace after = trace before ++ [entry] ∧
      entry.original = request ∧ entry.word = word ∧ entry.reply = reply := by
  change (reply, after) ∈ support ((simulateQ actual
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks (.root request, word))).run before) at called
  rw [agreement_source] at called
  obtain ⟨actualResult, reached, same⟩ := mem_support_map_peel _ _ called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨put, ⟨get, read, wrote⟩, derived⟩ := reached
  have getHistory := query_history setup ambient selected pairs publicKey challenge candidate exposed rootService
    (.inl (.inl .get)) before.1 get read
  have putHistory := query_history setup ambient selected pairs publicKey challenge candidate exposed rootService
    (.inl (.inl (.put {get.1 with server := {get.1.server with world :=
      {get.1.server.world with requests := get.1.server.world.requests ++
        RegistrationWorldAgreement.recorded (.root request)}}}))) get.2 put wrote
  have rootHistory := query_history setup ambient selected pairs publicKey challenge candidate exposed rootService
    (.inr (.inl (.inr (request, word)))) put.2 actualResult derived
  change get.2.1.2.2 = before.1.1.2.2 at getHistory
  change put.2.1.2.2 = get.2.1.2.2 at putHistory
  have stateEq := congrArg (fun value : _ × AState => value.2.1.1.2.2) same
  have replyEq := congrArg Prod.fst same
  refine ⟨⟨(put.2.1.1, put.2.1.2.1), request, word, actualResult.1⟩, ?_, rfl, rfl, replyEq.symm⟩
  simp only [advance, wordTrace, fixed, ite_true] at rootHistory
  exact stateEq.trans (rootHistory.trans (congrArg (· ++ _) (putHistory.trans getHistory)))

private abbrev Read := WordRead (Native (n := n) (source := source) (P := P)) KemSK

private def CompletedLast (past : List (Read (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : Frame) (state : AState) : Prop :=
  ∀ completed, frame.skeleton = .ServerComplete completed →
    ∃ root : Root, ∃ traced entry,
      state.2.pending = some root ∧ trace state = past ++ traced ++ [entry] ∧
      entry.original = root.original ∧ entry.word = root.word ∧ entry.reply = .Some completed.root.bytes

private theorem step_last (past : List (Read (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (initial final : Frame) (before after : AState) (traced : past <+: trace before)
    (prior : CompletedLast past initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks model)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)).run before)) :
    CompletedLast past final after := by
  intro completed finished
  have localSupport : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial) := by
    apply OracleComp.support_simulateQ_run'_subset (interpretation checks model) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨(.ok final, after), supported, rfl⟩
  rcases RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.word_predecessor candidate initial final completed finished localSupport with root | terminal
  · obtain ⟨pending, phase⟩ := root
    rcases initial with ⟨skeleton, word⟩
    dsimp only at phase
    subst skeleton
    obtain ⟨request, reply, middle, requested, called, stateEq, replyEq⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step model checks
        pending word final completed before after supported finished
    subst after
    have fixed := RegistrationNativePlatformPublicAdapterArchivalRootService.pending_fixed
      (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) request requested
    obtain ⟨entry, appended, original, recordedWord, recordedReply⟩ :=
      root_trace setup checks ambient selected pairs publicKey challenge candidate exposed rootService request word fixed before middle reply called
    obtain ⟨earlier, history⟩ := traced
    refine ⟨⟨request, word⟩, earlier, entry, ?_, ?_, original, recordedWord, recordedReply.trans replyEq⟩
    · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.pending_recorded
        setup checks ambient selected pairs publicKey challenge candidate exposed rootService request word before middle reply called
    · rw [appended, history]
  · rcases initial with ⟨skeleton, word⟩
    dsimp only at terminal
    subst skeleton
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    have states : after = before := congrArg Prod.snd supported
    rw [states]
    exact prior completed rfl

private theorem drive_last (fuel : Nat)
    (past : List (Read (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (initial final : Frame) (before after : AState) (traced : past <+: trace before)
    (prior : CompletedLast past initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks model)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)).run before)) :
    CompletedLast past final after := by
  induction fuel generalizing initial final before after with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | succ fuel ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, simulateQ_bind,
      StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
    cases result with
    | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | ok next =>
      have preserved := step_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
        past initial next before middle traced prior called
      have raw := called
      change (.ok next, middle) ∈ support ((simulateQ
        (actual ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)).run before) at raw
      rw [QueryImpl.simulateQ_compose] at raw
      have extended := retained_prefix setup ambient selected pairs publicKey challenge candidate exposed rootService
        _ before (RustM.ok next, middle) raw
      exact ih next final middle after (traced.trans extended) preserved continued

private theorem server_last (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (final : Frame) (before after : AState)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks model)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control .Fresh authenticated)).run before)) :
    CompletedLast (trace before) final after := by
  obtain ⟨initial, started⟩ := BeaconcryptCore.PanicFreedom.KeyAgreement.begin_server_agreement_total control .Fresh authenticated
  have prior : CompletedLast (trace before) ⟨initial, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before := by
    intro accepted impossible
    rw [(BeaconcryptCore.Refinement.KeyAgreement.server_entry_refines control authenticated).2] at started
    simp only [agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, bind_tc_ok] at started
    cases RustM.ok.inj (started.trans (congrArg RustM.ok impossible))
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordEntry.server, started,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  exact drive_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
    9 _ _ final before after (List.prefix_refl _) prior supported

private theorem quiet_receipt (query : (Query).Domain) (before : AState) (result : (Query).Range query × AState)
    (unchanged : ∀ reply receipts, RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step query reply receipts = receipts)
    (called : result ∈ support ((actual query).run before)) :
    result.2.2 = before.2 :=
  (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported model query before result called).2.trans
    (unchanged result.1 before.2)

private theorem begin_last (authenticated : registration.AuthenticatedInit) (final : Frame)
    (completed : agreement.ServerAgreement) (before after : AState)
    (finished : final.skeleton = .ServerComplete completed)
    (supported : (.ok final, after) ∈ support ((simulateQ actual
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    CompletedLast (trace before) final after ∧
      after.2.context = before.2.context ∧ after.2.retained = before.2.retained := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, simulateQ_bind,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_receipt setup ambient selected pairs publicKey challenge candidate exposed rootService
    (.inl (.inl .get)) before (current, middle) (fun _ _ => rfl) called
  have unchangedTrace : trace middle = trace before :=
    retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
      (.inl (.inl .get)) before (current, middle) called
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    have impossible : (agreement.AgreementEffect.Rejected .None) = .ServerComplete completed :=
      (congrArg (fun value => value.skeleton) (RustM.ok.inj continued.1)).symm.trans finished
    cases impossible
  · rw [← QueryImpl.simulateQ_compose] at continued
    have fields := RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.server_pending
      model checks current.server.control authenticated final completed middle after finished continued
    rw [unchanged] at fields
    refine ⟨?_, fields.2⟩
    rw [← unchangedTrace]
    exact server_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
      current.server.control authenticated final middle after continued

open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Binding Context step)

/-- The retained binding of this Accept records the final root read in the trace suffix appended by this call. -/
def AcceptTraceLast (handle : Nat) (before after : AState) : Prop :=
  ∃ binding : Binding, ∃ (earlier : List (Read (n := n) (source := source) (P := P) (KemSK := KemSK))) (entry : Read),
    after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧
    trace after = trace before ++ earlier ++ [entry] ∧ entry.original = binding.root.original ∧
    entry.word = binding.root.word ∧ entry.reply = .Some binding.accepted.root.bytes

private theorem after_begin_last (authenticated : registration.AuthenticatedInit) (context : Context) (handle : Nat)
    (before after : AState) (stored : before.2.context = some context)
    (called : (.ok (some handle), after) ∈ support ((simulateQ actual
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    AcceptTraceLast handle before after := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨result, middle⟩, begun, continued⟩ := called
  cases result with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    cases continued.1
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    cases continued.1
  | ok frame =>
    rcases frame with ⟨skeleton, word⟩
    cases skeleton
    all_goals try (solve | simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1)
    rename_i accepted
    obtain ⟨last, fields⟩ := begin_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
      authenticated ⟨.ServerComplete accepted, word⟩ accepted before middle rfl begun
    obtain ⟨root, earlier, entry, pending, appended, original, marker, reply⟩ := last accepted rfl
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] at continued
    change (.ok (some handle), after) ∈ support ((actual (.inl (.inr (.retain accepted)))).run middle) at continued
    have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
      model (.inl (.inr (.retain accepted))) middle (.ok (some handle), after) continued).2
    simp only [step, fields.1, stored, pending, fields.2] at recorded
    have unchanged : trace after = trace middle :=
      retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
        (.inl (.inr (.retain accepted))) middle (.ok (some handle), after) continued
    exact ⟨⟨context, root, accepted, handle⟩, earlier, entry, congrArg (·.retained) recorded, rfl,
      unchanged.trans appended, original, marker, reply⟩

private theorem after_authentication_last (authenticated : registration.AuthenticatedInit) (context : Context)
    (handle : Nat) (before after : AState) (stored : before.2.context = some context)
    (called : (.ok (some handle), after) ∈ support ((simulateQ actual
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    AcceptTraceLast handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨current, middle⟩, got, continued⟩ := called
  have getReceipt := quiet_receipt setup ambient selected pairs publicKey challenge candidate exposed rootService
    (.inl (.inl .get)) before (current, middle) (fun _ _ => rfl) got
  have getTrace : trace middle = trace before :=
    retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
      (.inl (.inl .get)) before (current, middle) got
  split at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    cases RustM.ok.inj continued.1
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨⟨admitted, latest⟩, reserved, continued⟩ := continued
    cases admitted with
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases RustM.ok.inj continued.1
    | true =>
      have reserveReceipt := quiet_receipt setup ambient selected pairs publicKey challenge candidate exposed rootService
        (.inl (.inr .reserve)) middle (true, latest) (fun _ _ => rfl) reserved
      have reserveTrace : trace latest = trace middle :=
        retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
          (.inl (.inr .reserve)) middle (true, latest) reserved
      have contextNow : latest.2.context = some context := by rw [reserveReceipt, getReceipt]; exact stored
      have last := after_begin_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
        authenticated context handle latest after contextNow continued
      have records : latest.2.retained = before.2.retained :=
        congrArg State.retained (reserveReceipt.trans getReceipt)
      simpa only [AcceptTraceLast, records, reserveTrace, getTrace] using last

private theorem after_pin_last (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (handle : Nat) (before after : AState)
    (called : (.ok (some handle), after) ∈ support ((simulateQ actual
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    AcceptTraceLast handle before after := by
  cases pin with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at called
    cases called.1
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at called
    cases called.1
  | ok optional =>
    cases optional with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure,
        StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at called
      cases RustM.ok.inj called.1
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind,
        simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
      obtain ⟨⟨checked, middle⟩, ranAuth, continued⟩ := called
      cases checked with
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
        cases continued.1
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
        cases continued.1
      | ok response =>
        rcases response with ⟨events, decision⟩
        cases decision
        all_goals try (solve | simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases RustM.ok.inj continued.1)
        rename_i authenticated
        have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported model
          (.inl (.inr (.authenticate pin packet))) before (.ok (events, .Accepted authenticated), middle) ranAuth).2
        simp only [step] at recorded
        have contextNow : middle.2.context = some ⟨packet, authenticated⟩ := by rw [recorded]
        have unchanged : trace middle = trace before :=
          retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
            (.inl (.inr (.authenticate pin packet))) before (.ok (events, .Accepted authenticated), middle) ranAuth
        have last := after_authentication_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
          authenticated ⟨packet, authenticated⟩ handle middle after contextNow continued
        simpa only [AcceptTraceLast, congrArg State.retained recorded, unchanged] using last

private theorem accept_last (packet : registration.InitPacket) (handle : Nat) (before after : AState)
    (called : (.ok (some handle), after) ∈ support ((simulateQ actual
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    AcceptTraceLast handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨pin, middle⟩, fetched, continued⟩ := called
  have receipt := quiet_receipt setup ambient selected pairs publicKey challenge candidate exposed rootService
    (.inl (.inr .pin)) before (pin, middle) (fun _ _ => rfl) fetched
  have unchanged : trace middle = trace before :=
    retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
      (.inl (.inr .pin)) before (pin, middle) fetched
  have last := after_pin_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
    packet pin handle middle after continued
  have records : middle.2.retained = before.2.retained := congrArg State.retained receipt
  simpa only [AcceptTraceLast, records, unchanged] using last

/-- A successful typed Accept appends its authenticated binding and ends the new trace with that binding's root read. -/
theorem typed_accept_last (packet : registration.InitPacket) (handle : Nat) (before after : AState)
    (called : (.ok (some handle), after) ∈ support ((simulateQ actual
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    AcceptTraceLast handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨unitReply, latest⟩, ⟨⟨current, middle⟩, read, wrote⟩, continued⟩ := called
  let update : (Query).Domain := .inl (.inl (.put {current with parsedAccepts := current.parsedAccepts + 1}))
  have getReceipt := quiet_receipt setup ambient selected pairs publicKey challenge candidate exposed rootService
    (.inl (.inl .get)) before (current, middle) (fun _ _ => rfl) read
  have putReceipt := quiet_receipt setup ambient selected pairs publicKey challenge candidate exposed rootService
    update middle (unitReply, latest) (fun _ _ => rfl) wrote
  have getTrace : trace middle = trace before :=
    retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
      (.inl (.inl .get)) before (current, middle) read
  have putTrace : trace latest = trace middle :=
    retained_history setup ambient selected pairs publicKey challenge candidate exposed rootService
      update middle (unitReply, latest) wrote
  have last := accept_last setup checks ambient selected pairs publicKey challenge candidate exposed rootService
    packet handle latest after continued
  have records : latest.2.retained = before.2.retained := congrArg State.retained (putReceipt.trans getReceipt)
  simpa only [AcceptTraceLast, records, putTrace, getTrace] using last

#guard_full_output_values typed_accept_last includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.AcceptTraceLast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.AcceptTraceLast

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.typed_accept_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.typed_accept_last

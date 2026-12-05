-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle
import BeaconcryptCore.Computational.RegistrationAgreementMetadata
/-! Successful current agreement completion comes from the literal reached root request and its actual reply. The root preimage is private dependency metadata; the completed source candidate has already cleared its retained input. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut
open BeaconcryptCore.Refinement
open RegistrationAgreementExecutor

private theorem finish_not_server (state : agreement.AgreementState) (completed : agreement.ServerAgreement)
    (actual : agreement.finish_dh state = .ok (.ServerComplete completed)) : False := by
  cases inputEq : state.input with
  | Server control status verified binding =>
    obtain ⟨accepted, acceptedRun⟩ := BeaconcryptCore.PanicFreedom.server_accept_ok control verified status
      binding.server_pin.binding
      { ephemeral_public_key := state.ephemeral_public_key, kem_ciphertext := state.kem_ciphertext }
      { dh1 := state.dh1.bytes, dh2 := state.dh2.bytes, dh3 := state.dh3.bytes,
        dh4 := state.dh4.bytes, kem_shared_secret := state.kem.bytes }
    simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok, inputEq,
      session.RegistrationBinding.impl.server_pin, session.ServerAuthenticationPin.impl.binding, acceptedRun] at actual
    cases accepted with
    | Ok pair => cases RustM.ok.inj actual
    | Err error => cases RustM.ok.inj actual
  | Beacon control binding response application =>
    obtain ⟨prepared, preparedRun⟩ := BeaconcryptCore.PanicFreedom.beacon_prepare_finish_ok control
      { response_server_identity := response.identity_key, assigned_key_id := response.key_id,
        shared_secrets :=
          { dh1 := state.dh1.bytes, dh2 := state.dh2.bytes, dh3 := state.dh3.bytes,
            dh4 := state.dh4.bytes, kem_shared_secret := state.kem.bytes } }
    simp only [agreement.finish_dh, ratchet.RatchetChain.as_bytes, bind_tc_ok, inputEq, preparedRun] at actual
    cases prepared with
    | Ok candidate => cases RustM.ok.inj actual
    | Err error =>
      simp only [bind_tc_ok, pqxdh.beacon_abort_init] at actual
      cases RustM.ok.inj actual

/-- A completed source Server agreement is created only by root resumption; later driver steps merely retain that same terminal capability. -/
theorem predecessor {initial : agreement.AgreementEffect} (completed : agreement.ServerAgreement)
    (edge : Step initial (.ServerComplete completed)) :
    (∃ pending, initial = .RootKdf pending) ∨ initial = .ServerComplete completed := by
  cases edge with
  | convertPublic pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.ServerComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some key =>
      simp only [agreement.PublicConversionPending.resume] at resumed
      cases RustM.ok.inj resumed
  | convertSecret pending request reply final requested resumed =>
    cases reply with
    | false =>
      change pending.state.reject = .ok (.ServerComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | true =>
      cases inputEq : pending.state.input <;>
        simp only [agreement.SecretConversionPending.resume, inputEq, ↓reduceIte] at resumed <;>
        cases RustM.ok.inj resumed
  | generate pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.ServerComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some key =>
      simp only [agreement.EphemeralPending.resume] at resumed
      cases RustM.ok.inj resumed
  | encapsulate pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.ServerComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some pair =>
      rcases pair with ⟨ciphertext, shared⟩
      simp only [agreement.EncapsulationPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
      cases RustM.ok.inj resumed
  | decapsulate pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.ServerComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some shared =>
      simp only [agreement.DecapsulationPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
      cases RustM.ok.inj resumed
  | dh pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.ServerComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some shared =>
      cases positionEq : pending.position with
      | First | Second | Third =>
        simp only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
        cases RustM.ok.inj resumed
      | Fourth =>
        exact (finish_not_server {pending.state with dh4 := ⟨shared⟩} completed
          (by simpa only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes, bind_tc_ok] using resumed)).elim
  | root pending request reply final requested resumed => exact Or.inl ⟨pending, rfl⟩
  | server => exact Or.inr rfl

/-- Successful root resumption installs its literal reply while clearing the retained source preimage. -/
theorem resume_root (pending : agreement.RootKdfPending)
    (reply : core.option.Option (Array U8 32#usize)) (completed : agreement.ServerAgreement)
    (resumed : pending.resume reply = .ok (.ServerComplete completed)) :
    reply = .Some completed.root.bytes ∧
      completed.pending.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8 := by
  cases reply with
  | none =>
    rw [KeyAgreement.root_failure_refines] at resumed
    cases candidateEq : pending.candidate <;> simp only [candidateEq] at resumed <;>
      cases RustM.ok.inj resumed
  | some root =>
    rw [KeyAgreement.root_success_refines] at resumed
    cases candidateEq : pending.candidate with
    | Server candidate binding =>
      simp only [candidateEq] at resumed
      cases RustM.ok.inj resumed
      exact ⟨rfl, rfl⟩
    | Beacon candidate binding ciphertext =>
      simp only [candidateEq] at resumed
      cases RustM.ok.inj resumed

variable {n : Nat} {I KemSK E S : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev RootSpec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S
abbrev Root := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root S

noncomputable def interpretation (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl RegistrationAgreementExecutor.Spec (StateT (S × Trace (S := S)) ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation ∘ₛ
    RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement checks

def Witness
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (completed : agreement.ServerAgreement) (trace : Trace (S := S)) : Prop :=
  ∃ root ∈ trace.roots, ∃ pending : agreement.RootKdfPending,
    pending.request = .ok root.request ∧ root.reply = .Some completed.root.bytes ∧
      pending.resume root.reply = .ok (.ServerComplete completed) ∧
      completed.pending.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8 ∧
      root.sourceOrdinal = trace.position ∧ root.callback = trace.active ∧ root.callbackStart = trace.opening ∧
      ∃ after, (root.reply, after) ∈ support ((implementation (.inr (.inl root.request))).run root.before)

/-- The actual completed RootKdf source step records its own exact getter, actual reply and cleared completion, with no caller-supplied root equation. -/
theorem root_step (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (pending : agreement.RootKdfPending) (before after : S × Trace (S := S))
    (completed : agreement.ServerAgreement)
    (supported : (.ok (.ServerComplete completed), after) ∈ support
      ((simulateQ (interpretation checks implementation) (RegistrationAgreementExecutor.step (.RootKdf pending))).run before)) :
    Witness implementation completed after.2 := by
  obtain ⟨request, requested, _input, _info⟩ := KeyAgreement.root_request_refines pending
  simp only [RegistrationAgreementExecutor.step, requested, RegistrationAgreementExecutor.continueWith,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, same⟩ := supported
  have resumed : pending.resume reply = .ok (.ServerComplete completed) := (congrArg Prod.fst same).symm
  have middleEq : middle = after := (congrArg Prod.snd same).symm
  subst middle
  unfold interpretation at called
  rw [QueryImpl.apply_compose] at called
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨logged, _logged, rootCalled⟩ := called
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore, simulateQ_spec_query] at rootCalled
  have recorded := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.root_record implementation request
    logged.2 reply after rootCalled
  have fields := resume_root pending reply completed resumed
  have clock := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program implementation
    ((RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request)))
      logged.2 (reply, after) (by simpa only [simulateQ_spec_query] using rootCalled)
  refine ⟨⟨logged.2.2.position, logged.2.2.active, logged.2.1, request, reply, logged.2.2.opening⟩,
    ?_, pending, requested, fields.1, resumed, fields.2, clock.position.symm, clock.active.symm, clock.opening.symm, after.1, recorded.2⟩
  rw [recorded.1]
  exact List.mem_append_right _ (List.mem_singleton_self _)

def Covered
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (phase : agreement.AgreementEffect) (trace : Trace (S := S)) : Prop :=
  ∀ completed, phase = .ServerComplete completed → Witness implementation completed trace

/-- Every actual agreement step preserves its recorded completion witness; a new completion obtains its witness from the reached root callback. -/
theorem step (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial final : agreement.AgreementEffect) (before after : S × Trace (S := S))
    (prior : Covered implementation initial before.2)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation checks implementation) (RegistrationAgreementExecutor.step initial)).run before)) :
    Covered implementation final after.2 := by
  intro completed same
  subst final
  have edge : Step initial (.ServerComplete completed) := by
    apply step_sound initial (.ServerComplete completed)
    apply OracleComp.support_simulateQ_run'_subset (interpretation checks implementation) _ before
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst supported
  rcases predecessor completed edge with ⟨pending, rfl⟩ | rfl
  · exact root_step checks implementation pending before after completed supported
  · simp only [RegistrationAgreementExecutor.step, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at supported
    have states : after = before := congrArg Prod.snd supported
    rw [states]
    exact prior completed rfl

/-- The complete actual bounded agreement driver retains the same reached root request/reply witness through all terminal stuttering. -/
theorem drive (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (fuel : Nat) (initial final : agreement.AgreementEffect) (before after : S × Trace (S := S))
    (prior : Covered implementation initial before.2)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation checks implementation) (RegistrationAgreementExecutor.drive fuel initial)).run before)) :
    Covered implementation final after.2 := by
  induction fuel generalizing initial final before after with
  | zero =>
    simp only [RegistrationAgreementExecutor.drive, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at supported
    cases supported
    exact prior
  | succ fuel ih =>
    simp only [RegistrationAgreementExecutor.drive, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at supported
    obtain ⟨⟨word, middle⟩, called, continued⟩ := supported
    cases word with
    | fail error =>
      simp only [RegistrationAgreementExecutor.continueWith, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | div =>
      simp only [RegistrationAgreementExecutor.continueWith, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | ok phase =>
      exact ih phase final middle after (step checks implementation initial phase before middle prior called) continued


/-- The actual Server entry supplies its own root-request witness on every completed interpreted run; no starting completion witness is assumed. -/
theorem server (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (before after : S × Trace (S := S))
    (completed : agreement.ServerAgreement)
    (supported : (.ok (.ServerComplete completed), after) ∈ support
      ((simulateQ (interpretation checks implementation)
        (RegistrationAgreementExecutor.server control status authenticated)).run before)) :
    Witness implementation completed after.2 := by
  obtain ⟨initial, started⟩ := BeaconcryptCore.PanicFreedom.KeyAgreement.begin_server_agreement_total control status authenticated
  have prior : Covered implementation initial before.2 := by
    intro accepted impossible
    cases status with
    | Consumed =>
      rw [(KeyAgreement.server_entry_refines control authenticated).1] at started
      cases RustM.ok.inj (started.trans (congrArg RustM.ok impossible))
    | Fresh =>
      rw [(KeyAgreement.server_entry_refines control authenticated).2] at started
      simp only [agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, bind_tc_ok] at started
      cases RustM.ok.inj (started.trans (congrArg RustM.ok impossible))
  simp only [RegistrationAgreementExecutor.server, started, RegistrationAgreementExecutor.continueWith] at supported
  exact drive checks implementation 9 initial (.ServerComplete completed) before after prior supported completed rfl

/-- The same actual replay-checked RootServer entry reaches its root callback before producing a Server completion. -/
theorem begin (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (authenticated : registration.AuthenticatedInit) (before after : S × Trace (S := S))
    (completed : agreement.ServerAgreement)
    (supported : (.ok (.ServerComplete completed), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin checks authenticated)).run before)) :
    Witness implementation completed after.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.begin, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨selected, _called, continued⟩ := supported
  rw [← QueryImpl.simulateQ_compose, RegistrationReplaySchedule.begin_eq] at continued
  by_cases consumed : selected.1.server.consumed.contains (RegistrationReplaySchedule.identifier authenticated) = true
  · simp only [consumed, ite_true, simulateQ_pure, StateT.run_pure, mem_support_pure_iff,
      Prod.mk.injEq] at continued
    cases continued.1
  · simp only [consumed, Bool.false_eq_true, ite_false] at continued
    exact server checks implementation selected.1.server.control .Fresh authenticated selected.2 after completed continued


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.predecessor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.resume_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.resume_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.root_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.begin

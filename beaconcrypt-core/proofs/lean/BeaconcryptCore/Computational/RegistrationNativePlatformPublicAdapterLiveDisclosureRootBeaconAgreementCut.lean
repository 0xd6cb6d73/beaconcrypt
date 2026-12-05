-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon
import BeaconcryptCore.Computational.RegistrationAgreementMetadata
/-! Successful current Beacon agreement completion comes from the literal reached root request and its actual reply. The root preimage is private dependency metadata; the completed source candidate has already cleared its retained input. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut
open BeaconcryptCore.Refinement PqxdhRefinement
open RegistrationAgreementExecutor

private theorem finish_not_beacon (state : agreement.AgreementState) (completed : agreement.BeaconAgreement)
    (actual : agreement.finish_dh state = .ok (.BeaconComplete completed)) : False := by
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

/-- A completed source Beacon agreement is created only by root resumption; later driver steps merely retain that same terminal capability. -/
theorem predecessor {initial : agreement.AgreementEffect} (completed : agreement.BeaconAgreement)
    (edge : Step initial (.BeaconComplete completed)) :
    (∃ pending, initial = .RootKdf pending) ∨ initial = .BeaconComplete completed := by
  cases edge with
  | convertPublic pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.BeaconComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some key =>
      simp only [agreement.PublicConversionPending.resume] at resumed
      cases RustM.ok.inj resumed
  | convertSecret pending request reply final requested resumed =>
    cases reply with
    | false =>
      change pending.state.reject = .ok (.BeaconComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | true =>
      cases inputEq : pending.state.input <;>
        simp only [agreement.SecretConversionPending.resume, inputEq, ↓reduceIte] at resumed <;>
        cases RustM.ok.inj resumed
  | generate pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.BeaconComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some key =>
      simp only [agreement.EphemeralPending.resume] at resumed
      cases RustM.ok.inj resumed
  | encapsulate pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.BeaconComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some pair =>
      rcases pair with ⟨ciphertext, shared⟩
      simp only [agreement.EncapsulationPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
      cases RustM.ok.inj resumed
  | decapsulate pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.BeaconComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some shared =>
      simp only [agreement.DecapsulationPending.resume, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
      cases RustM.ok.inj resumed
  | dh pending request reply final requested resumed =>
    cases reply with
    | none =>
      change pending.state.reject = .ok (.BeaconComplete completed) at resumed
      rw [KeyAgreement.rejection_refines] at resumed
      cases RustM.ok.inj resumed
    | some shared =>
      cases positionEq : pending.position with
      | First | Second | Third =>
        simp only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes, bind_tc_ok] at resumed
        cases RustM.ok.inj resumed
      | Fourth =>
        exact (finish_not_beacon {pending.state with dh4 := ⟨shared⟩} completed
          (by simpa only [agreement.DhPending.resume, positionEq, ratchet.RatchetChain.from_bytes, bind_tc_ok] using resumed)).elim
  | root pending request reply final requested resumed => exact Or.inl ⟨pending, rfl⟩
  | beacon => exact Or.inr rfl

/-- Successful root resumption installs its literal reply while clearing the retained source preimage. -/
theorem resume_root (pending : agreement.RootKdfPending)
    (reply : core.option.Option (Array U8 32#usize)) (completed : agreement.BeaconAgreement)
    (resumed : pending.resume reply = .ok (.BeaconComplete completed)) :
    reply = .Some completed.root.bytes ∧
      completed.candidate.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8 := by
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
    | Beacon candidate binding ciphertext =>
      simp only [candidateEq] at resumed
      cases RustM.ok.inj resumed
      exact ⟨rfl, rfl⟩

variable {n : Nat} {I KemSK E S Auxiliary A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev RootSpec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S
abbrev Root := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root S
abbrev Local := RegistrationNativeBeaconFrontend.State source × RegistrationWorldAgreementCompiler.EnvState Auxiliary
abbrev Whole := Local (source := source) (Auxiliary := Auxiliary) × (S × Trace (S := S))
abbrev BeaconM := RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M
  (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)

noncomputable def evaluate
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : BeaconM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A) : StateT (Whole (source := source) (Auxiliary := Auxiliary) (S := S)) ProbComp A := fun before =>
  (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
      ((work.run before.1.1).run before.1.2)).run before.2

private theorem evaluate_pure
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (value : A) : evaluate implementation (pure value : BeaconM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A) = pure value := by
  funext before
  simp only [evaluate, StateT.run_pure, simulateQ_pure, map_pure]
  rfl

private theorem evaluate_bind
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : BeaconM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A) (next : A → BeaconM (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) B) :
    evaluate implementation (work >>= next) =
      (evaluate implementation work >>= fun value => evaluate implementation (next value)) := by
  funext before
  simp only [evaluate, StateT.run, StateT.monad_bind_def, StateT.bind,
    simulateQ_bind, map_bind, bind_map_left]

noncomputable def interpretation (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationAgreementExecutor.Spec (StateT (Whole (source := source) (Auxiliary := Auxiliary) (S := S)) ProbComp) :=
  fun query => evaluate implementation
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime query)

/-- Flattening the actual nested source state preserves the whole agreement tree and the original collector state at every leaf. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationAgreementExecutor.Spec A) :
    evaluate implementation (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
      (Auxiliary := Auxiliary) setup owner oneTime) work) =
      simulateQ (interpretation setup implementation owner oneTime) work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact evaluate_pure implementation value
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, evaluate_bind, ih, interpretation]
private theorem map_apply {X Y T : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT T m X) (before : T) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem lift_apply {X T : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : T) :
    (StateT.lift work : StateT T m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem modify_apply {T : Type} {m : Type → Type} [Monad m]
    (f : T → T) (before : T) : (modify f : StateT T m Unit) before = pure ((), f before) := rfl

private theorem root_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (request : agreement.RootKdfRequest) (before : Whole (source := source) (Auxiliary := Auxiliary) (S := S)) :
    (interpretation setup implementation owner oneTime (.root request)).run before =
      (fun result => (result.1, ((before.1.1, { before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.root request) }), result.2))) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation (.inr (.inl request))).run before.2 := by
  simp only [interpretation, evaluate, RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld,
    RegistrationNativeBeaconFrontend.updateEnv, StateT.run, StateT.monad_bind_def, StateT.bind,
    lift_apply, map_apply, modify_apply,
    simulateQ_pure, simulateQ_map, simulateQ_spec_query,
    pure_bind, bind_map_left, Functor.map_map]
  rfl

def Witness
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (completed : agreement.BeaconAgreement) (trace : Trace (S := S)) : Prop :=
  ∃ root ∈ trace.roots, ∃ pending : agreement.RootKdfPending,
    pending.request = .ok root.request ∧ root.reply = .Some completed.root.bytes ∧
      pending.resume root.reply = .ok (.BeaconComplete completed) ∧
      completed.candidate.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8 ∧
      root.sourceOrdinal = trace.position ∧ root.callback = trace.active ∧ root.callbackStart = trace.opening ∧
      ∃ after, (root.reply, after) ∈ support ((implementation (.inr (.inl root.request))).run root.before)

/-- The reached Beacon root demand records its exact pre-clear getter, actual reply and source completion under the original collector state. -/
theorem root_step (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : agreement.RootKdfPending)
    (before after : Whole (source := source) (Auxiliary := Auxiliary) (S := S))
    (completed : agreement.BeaconAgreement)
    (supported : (.ok (.BeaconComplete completed), after) ∈ support
      ((simulateQ (interpretation setup implementation owner oneTime) (RegistrationAgreementExecutor.step (.RootKdf pending))).run before)) :
    Witness implementation completed after.2.2 := by
  obtain ⟨request, requested, _input, _info⟩ := KeyAgreement.root_request_refines pending
  simp only [RegistrationAgreementExecutor.step, requested, RegistrationAgreementExecutor.continueWith,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, same⟩ := supported
  have resumed : pending.resume reply = .ok (.BeaconComplete completed) := (congrArg Prod.fst same).symm
  have middleEq : middle = after := (congrArg Prod.snd same).symm
  subst middle
  rw [root_query, support_map, Set.mem_image] at called
  obtain ⟨actual, rootCalled, actualEq⟩ := called
  have replyEq : actual.1 = reply := congrArg Prod.fst actualEq
  have stateEq : actual.2 = after.2 := congrArg (fun value => value.2.2) actualEq
  change (actual.1, actual.2) ∈ _ at rootCalled
  rw [replyEq, stateEq] at rootCalled
  have recorded := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.root_record implementation request
    before.2 reply after.2 rootCalled
  have fields := resume_root pending reply completed resumed
  have clock := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program implementation
    ((RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request)))
      before.2 (reply, after.2) (by simpa only [simulateQ_spec_query] using rootCalled)
  refine ⟨⟨before.2.2.position, before.2.2.active, before.2.1, request, reply, before.2.2.opening⟩,
    ?_, pending, requested, fields.1, resumed, fields.2, clock.position.symm, clock.active.symm, clock.opening.symm, after.2.1, recorded.2⟩
  rw [recorded.1]
  exact List.mem_append_right _ (List.mem_singleton_self _)

def Covered
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (phase : agreement.AgreementEffect) (trace : Trace (S := S)) : Prop :=
  ∀ completed, phase = .BeaconComplete completed → Witness implementation completed trace

/-- Every actual agreement step preserves its recorded completion witness; a new completion obtains its witness from the reached root callback. -/
theorem step (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (initial final : agreement.AgreementEffect) (before after : Whole (source := source) (Auxiliary := Auxiliary) (S := S))
    (prior : Covered implementation initial before.2.2)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation setup implementation owner oneTime) (RegistrationAgreementExecutor.step initial)).run before)) :
    Covered implementation final after.2.2 := by
  intro completed same
  subst final
  have edge : Step initial (.BeaconComplete completed) := by
    apply step_sound initial (.BeaconComplete completed)
    apply OracleComp.support_simulateQ_run'_subset (interpretation setup implementation owner oneTime) _ before
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst supported
  rcases predecessor completed edge with ⟨pending, rfl⟩ | rfl
  · exact root_step setup implementation owner oneTime pending before after completed supported
  · simp only [RegistrationAgreementExecutor.step, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at supported
    have states : after = before := congrArg Prod.snd supported
    rw [states]
    exact prior completed rfl

/-- The complete actual bounded agreement driver retains the same reached root request/reply witness through all terminal stuttering. -/
theorem drive (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (fuel : Nat) (initial final : agreement.AgreementEffect) (before after : Whole (source := source) (Auxiliary := Auxiliary) (S := S))
    (prior : Covered implementation initial before.2.2)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation setup implementation owner oneTime) (RegistrationAgreementExecutor.drive fuel initial)).run before)) :
    Covered implementation final after.2.2 := by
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
      exact ih phase final middle after (step setup implementation owner oneTime initial phase before middle prior called) continued


private theorem entry_not_beacon (authenticated : registration.AuthenticatedResponse)
    (completed : agreement.BeaconAgreement)
    (started : agreement.begin_beacon_agreement authenticated = .ok (.BeaconComplete completed)) : False := by
  by_cases hid : authenticated.control.expected_server_binding.identity_key_id =
      authenticated.binding.server_pin.binding.identity_key_id
  · by_cases hkey : absBytes authenticated.control.expected_server_binding.identity_public_key =
        absBytes authenticated.binding.server_pin.binding.identity_public_key
    all_goals simp [agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
      pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
      session.ServerAuthenticationPin.impl.binding, core.Array.Insts.CoreCmpPartialEqArray.ne,
      array_eq_abs, agreement.AgreementState.new, ratchet.RatchetChain.from_bytes,
      pqxdh.beacon_abort_init, hid, hkey] at started
  · have hne : authenticated.control.expected_server_binding.identity_key_id.val ≠
        authenticated.binding.server_pin.binding.identity_key_id.val :=
      fun h => hid (UScalar.eq_of_val_eq h)
    simp [agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
      pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
      session.ServerAuthenticationPin.impl.binding, pqxdh.beacon_abort_init, hne] at started


/-- Every completed actual Beacon agreement has reached its own root demand; mismatched bindings and all earlier failures are retained by the original entry. -/
theorem beacon (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (before after : Whole (source := source) (Auxiliary := Auxiliary) (S := S))
    (completed : agreement.BeaconAgreement)
    (supported : (.ok (.BeaconComplete completed), after) ∈ support
      ((simulateQ (interpretation setup implementation owner oneTime)
        (RegistrationAgreementExecutor.beacon authenticated)).run before)) :
    Witness implementation completed after.2.2 := by
  obtain ⟨initial, started⟩ := BeaconcryptCore.PanicFreedom.KeyAgreement.begin_beacon_agreement_total authenticated
  have prior : Covered implementation initial before.2.2 := by
    intro accepted impossible
    exact (entry_not_beacon authenticated accepted
      (started.trans (congrArg RustM.ok impossible))).elim
  simp only [RegistrationAgreementExecutor.beacon, started, RegistrationAgreementExecutor.continueWith] at supported
  exact drive setup implementation owner oneTime 9 initial (.BeaconComplete completed) before after prior supported completed rfl

/-- The original nested source execution itself supplies the exact reached root receipt, without a successful Finish or installation premise and without widening the collector's pre-demand backend. -/
theorem nested (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (owners nextOwners : RegistrationNativeBeaconFrontend.State source)
    (environment nextEnvironment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before after : S × Trace (S := S)) (completed : agreement.BeaconAgreement)
    (supported : (((.ok (.BeaconComplete completed), nextOwners), nextEnvironment), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
        (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
          setup owner oneTime) (RegistrationAgreementExecutor.beacon authenticated)).run owners).run environment)).run before)) :
    Witness implementation completed after.2 := by
  apply beacon setup implementation owner oneTime authenticated
    ((owners, environment), before) ((nextOwners, nextEnvironment), after) completed
  rw [← program]
  change (_, _) ∈ support (evaluate implementation _ ((owners, environment), before))
  simp only [evaluate, support_map]
  exact Set.mem_image_of_mem _ supported


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.predecessor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.resume_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.resume_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.root_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.nested

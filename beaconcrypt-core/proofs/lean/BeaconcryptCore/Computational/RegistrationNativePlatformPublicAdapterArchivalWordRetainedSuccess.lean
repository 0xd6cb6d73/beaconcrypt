-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut
/-! Successful fresh Word Accept reaches its actual root callback before retaining a token. Private receipt association follows the executable query sequence, without input/root injectivity or a caller pending-root premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Context Root Binding step instrument)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def agreementAfter (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) (before : State) : State :=
  match query with
  | (.root request, word) => {before with pending := some ⟨request, word⟩}
  | _ => before

private theorem bind_apply {T X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT T m X) (next : X → StateT T m Y) (before : T) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem pure_apply {T X : Type} {m : Type → Type} [Monad m] (value : X) (before : T) :
    (pure value : StateT T m X) before = pure (value, before) := rfl

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT T m X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Instrumenting one complete actual agreement callback records its original root descriptor exactly at the root query; the native request-log get/put and every other primitive preserve the prior receipt state. -/
theorem agreement_receipt (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) (before : State) :
    (simulateQ (instrument (n := n) (source := source) (E := E) (KemSK := KemSK))
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before =
      (fun reply => (reply, agreementAfter query before)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query := by
  rcases query with ⟨request, word⟩
  cases request <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      bind_apply, pure_apply, instrument, step, StateT.run, bind_map_left, map_bind,
      agreementAfter]
  all_goals try rfl
  case encapsulate key =>
    cases key <;> dsimp only
    all_goals first | rfl | split
    all_goals simp only [simulateQ_pure, simulateQ_map, simulateQ_spec_query, instrument, step,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, map_apply, pure_apply,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
    bind_pure_comp, map_bind, Functor.map_map]
    all_goals rfl

private theorem receipt_factor
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A) (before : S × State) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before =
      (fun result => (result.1.1, (result.2, result.1.2))) <$>
        (simulateQ service ((simulateQ instrument work).run before.2)).run before.1 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, instrument,
      RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation, StateT.run,
      bind_apply, map_bind, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 (result.2, step query result.1 before.2)

/-- The literal actual service and complete private receipts remain jointly distributed through one native-log/primitive agreement callback. -/
theorem agreement_source
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) (before : S × State) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before =
      (fun result => (result.1, (result.2, agreementAfter query before.2))) <$>
        (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before.1 := by
  rw [receipt_factor, agreement_receipt]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

private theorem observe_server (result : RustM agreement.AgreementEffect × RegistrationNativeSecretWord.Word)
    (completed : agreement.ServerAgreement) (word : RegistrationNativeSecretWord.Word)
    (same : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe result = .ok (.ServerComplete completed, word)) :
    result.1 = .ok (.ServerComplete completed) := by
  rcases result with ⟨result, retained⟩
  cases result with
  | fail error | div => cases same
  | ok phase =>
    have fields : (phase, retained) = (.ServerComplete completed, word) := RustM.ok.inj same
    exact congrArg (fun value => RustM.ok value.1) fields

/-- A successful candidate-free agreement step can first create Server completion only from its literal root phase. The source predecessor theorem is applied through the actual local Word realization, not a caller phase equation. -/
theorem word_predecessor (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (initial final : Frame) (completed : agreement.ServerAgreement)
    (finished : final.skeleton = .ServerComplete completed)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)) :
    (∃ pending, initial.skeleton = .RootKdf pending) ∨ initial.skeleton = .ServerComplete completed := by
  have mapped : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate (.ok final) ∈
      support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate <$>
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ supported
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step_realize] at mapped
  obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ mapped
  have phase : actual.1 = .ok (.ServerComplete completed) := by
    apply observe_server actual completed final.word
    have same' : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe actual =
        .ok (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate final, final.word) := same.symm
    have evaluated : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate final =
        .ServerComplete completed := by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate, finished,
        RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase]
    exact same'.trans (congrArg RustM.ok (congrArg (fun value => (value, final.word)) evaluated))

  have original : .ok (.ServerComplete completed) ∈ support
      (RegistrationAgreementExecutor.step (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate initial)) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate) _ initial.word
    rw [StateT.run'_eq, support_map]
    exact ⟨actual, called, phase⟩
  have edge := RegistrationAgreementExecutor.step_sound _ _ original
  rcases RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.predecessor completed edge with root | terminal
  · obtain ⟨pending, same⟩ := root
    rcases initial with ⟨skeleton, word⟩
    cases skeleton <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate,
        RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase] at same
    all_goals first | exact Or.inl ⟨_, rfl⟩ | cases same
  · rcases initial with ⟨skeleton, word⟩
    cases skeleton <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate,
        RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase] at terminal
    all_goals first | exact Or.inr terminal | cases terminal

noncomputable def interpretation (checks : PqxdhServerAuthExperiment.Checks)
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT (S × State) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service ∘ₛ
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks

private theorem agreement_supported
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request) (before after : S × State)
    (reply : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query)
    (supported : (reply, after) ∈ support ((interpretation checks service query).run before)) :
    after.2 = agreementAfter query before.2 := by
  change (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before) at supported
  rw [agreement_source] at supported
  obtain ⟨actual, _called, same⟩ := mem_support_map_peel _ _ supported
  exact congrArg (fun result => result.2.2) same

private def Covered (frame : Frame) (receipts : State) : Prop :=
  ∀ completed, frame.skeleton = .ServerComplete completed → receipts.pending.isSome

private theorem root_step
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (pending : agreement.RootKdfPending)
    (word : RegistrationNativeSecretWord.Word) (final : Frame) (before after : S × State)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation checks service)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.RootKdf pending, word⟩)).run before)) :
    after.2.pending.isSome := by
  let actual := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  obtain ⟨request, requested, _input, _info⟩ := BeaconcryptCore.Refinement.KeyAgreement.root_request_refines actual
  change actual.request = .ok request at requested
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, actual, requested,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, same⟩ := supported
  have states : after = middle := congrArg Prod.snd same
  rw [states, agreement_supported service checks (.root request, word) before middle reply called]
  rfl

private theorem step_covered
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (initial final : Frame) (before after : S × State)
    (prior : Covered initial before.2)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation checks service)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)).run before)) :
    Covered final after.2 := by
  intro completed finished
  have localSupport : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial) := by
    apply OracleComp.support_simulateQ_run'_subset (interpretation checks service) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨(.ok final, after), supported, rfl⟩
  rcases word_predecessor ⟨List.replicate 32 0, by simp⟩ initial final completed finished localSupport with root | terminal
  · obtain ⟨pending, phase⟩ := root
    rcases initial with ⟨skeleton, word⟩
    dsimp only at phase
    subst skeleton
    exact root_step service checks pending word final before after supported
  · rcases initial with ⟨skeleton, word⟩
    dsimp only at terminal
    subst skeleton
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    have states : after = before := congrArg Prod.snd supported
    rw [states]
    exact prior completed rfl

private theorem drive_covered
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (fuel : Nat) (initial final : Frame) (before after : S × State)
    (prior : Covered initial before.2)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation checks service)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)).run before)) :
    Covered final after.2 := by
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
    | ok next => exact ih next final middle after (step_covered service checks initial next before middle prior called) continued

private theorem agreement_program_frame
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec A)
    (before after : S × State) (result : A)
    (supported : (result, after) ∈ support ((simulateQ (interpretation checks service) work).run before)) :
    after.2.context = before.2.context ∧ after.2.retained = before.2.retained := by
  induction work using OracleComp.inductionOn generalizing before after result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨rfl, rfl⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    have preserved := ih reply middle after result continued
    rw [agreement_supported service checks query before middle reply called] at preserved
    rcases query with ⟨query, word⟩
    cases query <;> exact preserved

/-- The fresh actual Server entry cannot start completed. Every supported completion has reached a new root descriptor in this same run, while its authenticated packet context and prior retained bindings remain unchanged. -/
theorem server_pending
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (control : pqxdh.ServerState)
    (authenticated : registration.AuthenticatedInit) (final : Frame) (completed : agreement.ServerAgreement)
    (before after : S × State) (finished : final.skeleton = .ServerComplete completed)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (interpretation checks service)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control .Fresh authenticated)).run before)) :
    after.2.pending.isSome ∧ after.2.context = before.2.context ∧ after.2.retained = before.2.retained := by
  have fields := agreement_program_frame service checks
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control .Fresh authenticated) before after (.ok final) supported
  obtain ⟨initial, started⟩ := BeaconcryptCore.PanicFreedom.KeyAgreement.begin_server_agreement_total control .Fresh authenticated
  have prior : Covered ⟨initial, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before.2 := by
    intro accepted impossible
    rw [(BeaconcryptCore.Refinement.KeyAgreement.server_entry_refines control authenticated).2] at started
    simp only [agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, bind_tc_ok] at started
    cases RustM.ok.inj (started.trans (congrArg RustM.ok impossible))
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordEntry.server, started,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  exact ⟨drive_covered service checks 9 _ final before after prior supported completed finished, fields⟩

private theorem quiet_supported
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (unchanged : ∀ reply receipts, step query reply receipts = receipts)
    (before after : S × State) (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service query).run before)) :
    after.2 = before.2 := by
  have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before (reply, after) supported).2
  exact recorded.trans (unchanged reply before.2)

private theorem begin_pending
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit)
    (final : Frame) (completed : agreement.ServerAgreement) (before after : S × State)
    (finished : final.skeleton = .ServerComplete completed)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    after.2.pending.isSome ∧ after.2.context = before.2.context ∧ after.2.retained = before.2.retained := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    have impossible : (agreement.AgreementEffect.Rejected .None) = .ServerComplete completed :=
      (congrArg (fun value => value.skeleton) (RustM.ok.inj continued.1)).symm.trans finished
    cases impossible
  · rw [← QueryImpl.simulateQ_compose] at continued
    have actual := server_pending service checks current.server.control authenticated final completed middle after finished continued
    rw [unchanged] at actual
    exact actual

def Appended
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (packet : registration.InitPacket) (handle : Nat) (before after : S × State) : Prop :=
  ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧
    binding.handle = handle ∧ binding.context.packet = packet ∧
    ∃ leaf : S, (.ok (some handle), after.1) ∈ support
      ((service (.inl (.inr (.retain binding.accepted)))).run leaf)

private theorem begin_retained
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit)
    (context : Context) (handle : Nat) (before after : S × State)
    (stored : before.2.context = some context)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    Appended service context.packet handle before after := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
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
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1)
    rename_i accepted
    have reached := begin_pending service checks authenticated ⟨.ServerComplete accepted, word⟩ accepted before middle rfl called
    obtain ⟨root, pending⟩ := Option.isSome_iff_exists.mp reached.1
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] at continued
    change (.ok (some handle), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service
        (.inl (.inr (.retain accepted)))).run middle) at continued
    have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service
      (.inl (.inr (.retain accepted))) middle (.ok (some handle), after) continued).2
    simp only [step, reached.2.1, stored, pending] at recorded
    refine ⟨⟨context, root, accepted, handle⟩, ?_, rfl, rfl, middle.1, ?_⟩
    · rw [recorded, reached.2.2]
    · exact (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service
        (.inl (.inr (.retain accepted))) middle (.ok (some handle), after) continued).1

private theorem afterAuthentication_retained
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit)
    (context : Context) (handle : Nat) (before after : S × State)
    (stored : before.2.context = some context)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    Appended service context.packet handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  split at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    cases RustM.ok.inj continued.1
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨⟨admitted, latest⟩, reserved, continued⟩ := continued
    have still := quiet_supported service (.inl (.inr .reserve)) (fun _ _ => rfl) middle latest admitted reserved
    cases admitted with
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff, Prod.mk.injEq] at continued
      cases RustM.ok.inj continued.1
    | true =>
      have contextNow : latest.2.context = some context := by rw [still, unchanged]; exact stored
      have actual := begin_retained service checks authenticated context handle latest after contextNow continued
      simpa only [Appended, still, unchanged] using actual

private theorem afterPin_retained
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (handle : Nat)
    (before after : S × State)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    Appended service packet handle before after := by
  cases pin with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
    cases supported.1
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
    cases supported.1
  | ok optional =>
    cases optional with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
      cases RustM.ok.inj supported.1
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨checked, middle⟩, called, continued⟩ := supported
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
        all_goals try (solve | simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff,
          Prod.mk.injEq] at continued; cases RustM.ok.inj continued.1)
        rename_i authenticated
        have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service
          (.inl (.inr (.authenticate pin packet))) before (.ok (events, .Accepted authenticated), middle) called).2
        simp only [step] at recorded
        have contextNow : middle.2.context = some ⟨packet, authenticated⟩ := by rw [recorded]
        have actual := afterAuthentication_retained service checks authenticated ⟨packet, authenticated⟩ handle middle after contextNow continued
        simpa only [Appended, recorded] using actual

private theorem accept_retained
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    Appended service packet handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inr .pin)) (fun _ _ => rfl) before middle pin called
  have actual := afterPin_retained service checks packet pin handle middle after continued
  simpa only [Appended, unchanged] using actual

private theorem typedAccept_appended
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    Appended service packet handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨unitReply, latest⟩, ⟨⟨current, middle⟩, read, wrote⟩, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current read
  have still := quiet_supported service
    (.inl (.inl (.put {current with parsedAccepts := current.parsedAccepts + 1})))
    (fun _ _ => rfl) middle latest unitReply wrote
  have actual := accept_retained service checks packet handle latest after continued
  simpa only [Appended, still, unchanged] using actual

/-- Any successful actual instrumented typed Accept appends exactly one same-run root/authentication/token binding for its literal input packet and returned native handle, deriving pending root presence from the complete fresh source driver. -/
theorem typedAccept_supported
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧
      binding.handle = handle ∧ binding.context.packet = packet := by
  obtain ⟨binding, retained, returned, literal, _leaf⟩ := typedAccept_appended service checks packet handle before after supported
  exact ⟨binding, retained, returned, literal⟩

/-- The appended same-run binding also identifies an actual supported underlying retention call for its exact accepted agreement, ending at the complete final source state. -/
theorem typedAccept_leaf
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧
      binding.handle = handle ∧ binding.context.packet = packet ∧
      ∃ leaf : S, (.ok (some handle), after.1) ∈ support
        ((service (.inl (.inr (.retain binding.accepted)))).run leaf) :=
  typedAccept_appended service checks packet handle before after supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.word_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.word_predecessor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.server_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.server_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf

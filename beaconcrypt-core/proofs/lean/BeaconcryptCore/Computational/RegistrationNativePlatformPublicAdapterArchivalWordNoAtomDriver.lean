-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtom
/-! The fresh current Server Word driver preserves literal words and pending descriptors under the concrete later-getter laws. Root receipts follow the actual query sequence; no root/input injectivity or starting completion assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame advance continueWith)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Root)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtom (LocalLaw ReplySafe)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation agreementAfter)
variable {n : Nat} {KemSK E S Req : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

 def PendingSafe (before : State) : Prop := ∀ root, before.pending = some root → root.word ≠ Word.atom
 def Invariant (good : S → Prop) (frame : Frame) (before : S × State) : Prop :=
  good before.1 ∧ frame.word ≠ Word.atom ∧ PendingSafe before.2

variable (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (good : S → Prop) (law : LocalLaw service good) (checks : PqxdhServerAuthExperiment.Checks)

include law in
private theorem call_safe
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (before after : S × State) (ready : good before.1) (wordSafe : query.2 ≠ Word.atom)
    (pendingSafe : PendingSafe before.2)
    (reply : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query)
    (supported : (reply, after) ∈ support ((interpretation checks service query).run before)) :
    good after.1 ∧ ReplySafe query reply ∧ PendingSafe after.2 := by
  change (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_source] at supported
  obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ supported
  have safe := RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.agreement_safe service good law checks query before.1 ready actual called
  have state : after.2 = agreementAfter query before.2 := congrArg (fun result => result.2.2) same
  have native : after.1 = actual.2 := congrArg (fun result => result.2.1) same
  have result : reply = actual.1 := congrArg Prod.fst same
  refine ⟨native ▸ safe.1, result ▸ safe.2, ?_⟩
  rw [state]
  rcases query with ⟨query, word⟩
  cases query
  all_goals try exact pendingSafe
  intro root stored
  have sameRoot : root = _ := Option.some.inj stored.symm
  rw [sameRoot]
  exact wordSafe

private def single (request : RustM Req)
    (query : Req → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (finish : (request : Req) → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (query request) → RustM Frame) :
    OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (RustM Frame) :=
  continueWith request fun request => do
    let reply ← RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (query request)
    pure (finish request reply)

include law in
private theorem single_safe (request : RustM Req)
    (query : Req → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Request)
    (finish : (request : Req) → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (query request) → RustM Frame)
    (before after : S × State) (final : Frame) (ready : good before.1) (pendingSafe : PendingSafe before.2)
    (wordSafe : ∀ request, (query request).2 ≠ Word.atom)
    (replySafe : ∀ request reply final, ReplySafe (query request) reply → finish request reply = .ok final → final.word ≠ Word.atom)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks service) (single request query finish)).run before)) :
    Invariant good final after := by
  cases request with
  | fail error =>
    simp only [single, continueWith, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
    cases supported.1
  | div =>
    simp only [single, continueWith, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
    cases supported.1
  | ok request =>
    simp only [single, continueWith, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, same⟩ := supported
    have safe := call_safe service good law checks (query request) before middle ready (wordSafe request) pendingSafe reply called
    have resumed : finish request reply = .ok final := (congrArg Prod.fst same).symm
    have states : after = middle := congrArg Prod.snd same
    rw [states]
    exact ⟨safe.1, replySafe request reply final safe.2.1 resumed, safe.2.2⟩

private theorem advance_word (word : Word) (result : RustM agreement.AgreementEffect) (final : Frame)
    (resumed : advance word result = .ok final) : final.word = word := by
  cases result <;> cases resumed
  rfl

include law in
private theorem unchanged_safe (word : Word) (request : RustM Req)
    (query : Req → RegistrationAgreementExecutor.Request)
    (resume : (request : Req) → RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (query request, word) → RustM agreement.AgreementEffect)
    (before after : S × State) (final : Frame) (ready : good before.1) (pendingSafe : PendingSafe before.2)
    (wordSafe : word ≠ Word.atom)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks service)
      (single request (fun request => (query request, word)) (fun request reply => advance word (resume request reply)))).run before)) :
    Invariant good final after := by
  apply single_safe service good law checks request _ _ before after final ready pendingSafe (fun _ => wordSafe) _ supported
  intro request reply final _safe resumed
  rw [advance_word word (resume request reply) final resumed]
  exact wordSafe

include law in
theorem step (initial final : Frame) (before after : S × State)
    (prior : Invariant good initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks service)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)).run before)) :
    Invariant good final after := by
  rcases initial with ⟨skeleton, word⟩
  rcases prior with ⟨ready, wordSafe, pendingSafe⟩
  cases skeleton with
  | ConvertPublic original =>
    let pending : agreement.PublicConversionPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    exact unchanged_safe service good law checks word pending.public_key .convertPublic (fun _ => pending.resume)
      before after final ready pendingSafe wordSafe supported
  | ConvertSecret original =>
    let pending : agreement.SecretConversionPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    exact unchanged_safe service good law checks word pending.secret_role .convertSecret (fun _ => pending.resume)
      before after final ready pendingSafe wordSafe supported
  | GenerateEphemeral original =>
    let pending : agreement.EphemeralPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    exact unchanged_safe service good law checks word pending.role .generate (fun _ => pending.resume)
      before after final ready pendingSafe wordSafe supported
  | Dh original =>
    let pending : agreement.DhPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, original.position⟩
    exact unchanged_safe service good law checks word pending.request .dh (fun _ => pending.resume)
      before after final ready pendingSafe wordSafe supported
  | RootKdf original =>
    let pending : agreement.RootKdfPending := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
    exact unchanged_safe service good law checks word pending.request .root (fun _ => pending.resume)
      before after final ready pendingSafe wordSafe supported
  | Encapsulate original =>
    let pending : agreement.EncapsulationPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    let finish : (request : core.option.Option (Array Std.U8 1184#usize)) →
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.encapsulate request, word) → RustM Frame := fun _ reply =>
      match reply with
      | .None => advance word (pending.resume .None)
      | .Some pair => advance pair.2 (pending.resume (.Some (pair.1, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)))
    have source : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Encapsulate original, word⟩ =
        single pending.public_key (fun request => (.encapsulate request, word)) finish := by
      change continueWith pending.public_key _ = continueWith pending.public_key _
      apply congrArg (continueWith pending.public_key)
      funext request
      apply bind_congr
      intro reply
      cases reply <;> rfl
    rw [source] at supported
    apply single_safe service good law checks pending.public_key _ finish before after final ready pendingSafe (fun _ => wordSafe) _ supported
    intro request reply final safe resumed
    cases reply with
    | none =>
      rw [advance_word word (pending.resume .None) final resumed]
      exact wordSafe
    | some pair =>
      rw [advance_word pair.2 (pending.resume (.Some (pair.1, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero))) final resumed]
      exact safe
  | Decapsulate original =>
    let pending : agreement.DecapsulationPending := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem original.state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩
    let finish : (request : core.option.Option (Array Std.U8 1088#usize)) →
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.decapsulate request, word) → RustM Frame := fun _ reply =>
      match reply with
      | .None => advance word (pending.resume .None)
      | .Some selected => advance selected (pending.resume (.Some RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero))
    have source : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Decapsulate original, word⟩ =
        single pending.ciphertext (fun request => (.decapsulate request, word)) finish := by
      change continueWith pending.ciphertext _ = continueWith pending.ciphertext _
      apply congrArg (continueWith pending.ciphertext)
      funext request
      apply bind_congr
      intro reply
      cases reply <;> rfl
    rw [source] at supported
    apply single_safe service good law checks pending.ciphertext _ finish before after final ready pendingSafe (fun _ => wordSafe) _ supported
    intro request reply final safe resumed
    cases reply with
    | none =>
      rw [advance_word word (pending.resume .None) final resumed]
      exact wordSafe
    | some selected =>
      rw [advance_word selected (pending.resume (.Some RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)) final resumed]
      exact safe
  | Rejected completed =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨ready, wordSafe, pendingSafe⟩
  | ServerComplete completed =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨ready, wordSafe, pendingSafe⟩
  | BeaconComplete completed =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨ready, wordSafe, pendingSafe⟩

include law in
theorem drive (fuel : Nat) (initial final : Frame) (before after : S × State)
    (prior : Invariant good initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks service)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)).run before)) :
    Invariant good final after := by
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
      simp only [continueWith, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | div =>
      simp only [continueWith, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | ok next => exact ih next final middle after (step service good law checks initial next before middle prior called) continued

include law in
theorem server (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (final : Frame) (before after : S × State)
    (ready : good before.1) (pendingSafe : PendingSafe before.2)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks service)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)).run before)) :
    Invariant good final after := by
  obtain ⟨initial, started⟩ := BeaconcryptCore.PanicFreedom.KeyAgreement.begin_server_agreement_total control status authenticated
  have prior : Invariant good ⟨initial, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before := by
    refine ⟨ready, ?_, pendingSafe⟩
    intro impossible
    cases impossible
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordEntry.server, started, advance, continueWith] at supported
  exact drive service good law checks 9 _ final before after prior supported

include law in
theorem begin (authenticated : registration.AuthenticatedInit) (final : Frame) (before after : S × State)
    (ready : good before.1) (pendingSafe : PendingSafe before.2)
    (supported : (.ok final, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    Invariant good final after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service
    (.inl (.inl .get)) before (current, middle) called
  have middleReady := law.preserved (.inl (.inl .get)) before.1 ready (current, middle.1) actual.1
  have unchanged : middle.2 = before.2 := actual.2
  have pendingNow : PendingSafe middle.2 := unchanged ▸ pendingSafe
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    cases continued
    refine ⟨middleReady, ?_, pendingNow⟩
    intro impossible
    cases impossible
  · rw [← QueryImpl.simulateQ_compose] at continued
    exact server service good law checks current.server.control .Fresh authenticated final middle after middleReady pendingNow continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.begin

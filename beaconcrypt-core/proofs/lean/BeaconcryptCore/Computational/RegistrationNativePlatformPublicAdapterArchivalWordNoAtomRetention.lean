-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver
/-! Later fresh typed Accept preserves the prior count of atom-root token bindings. Existing first-atom tokens remain retained; a new literal binding is established by actual callback execution and exact singleton append, without input/root injectivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding step)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver (PendingSafe)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation agreementAfter)
open RegistrationNativePlatformPublicAdapterArchivalWordNoAtom (LocalLaw)
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def atoms (before : State) : Nat := before.retained.countP (fun binding => decide (binding.root.word = Word.atom))

private theorem retain_atoms (accepted : agreement.ServerAgreement) (reply : RustM (Option Nat))
    (before : State) (safe : PendingSafe before) :
    atoms (step (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl (.inr (.retain accepted))) reply before) = atoms before := by
  cases reply with
  | fail error | div => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some handle =>
      cases context : before.context with
      | none => simp only [step, context]
      | some context =>
        cases pending : before.pending with
        | none => simp only [step, context, pending]
        | some root =>
          have literal := safe root pending
          simp [atoms, step, context, pending, literal]

variable (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (good : S → Prop) (law : LocalLaw service good) (checks : PqxdhServerAuthExperiment.Checks)

private theorem quiet_supported
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (unchanged : ∀ reply receipts, step query reply receipts = receipts)
    (before after : S × State) (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service query).run before)) :
    after.2 = before.2 := by
  have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before (reply, after) supported).2
  exact recorded.trans (unchanged reply before.2)

private theorem agreement_frame
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec A)
    (before after : S × State) (result : A)
    (supported : (result, after) ∈ support ((simulateQ (interpretation checks service) work).run before)) :
    after.2.retained = before.2.retained := by
  induction work using OracleComp.inductionOn generalizing before after result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    change (reply, middle) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before) at called
    rw [RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_source] at called
    obtain ⟨actual, _reached, same⟩ := mem_support_map_peel _ _ called
    have changed : middle.2.retained = (agreementAfter query before.2).retained := congrArg (fun value => value.2.2.retained) same
    have unchanged : (agreementAfter query before.2).retained = before.2.retained := by
      rcases query with ⟨query, word⟩
      cases query <;> rfl
    exact (ih reply middle after result continued).trans (changed.trans unchanged)

private theorem begin_frame (authenticated : registration.AuthenticatedInit)
    (result : RustM Frame) (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    after.2.retained = before.2.retained := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    have states : after = middle := congrArg Prod.snd continued
    rw [states, unchanged]
  · rw [← QueryImpl.simulateQ_compose] at continued
    exact (agreement_frame service checks _ middle after result continued).trans (congrArg State.retained unchanged)

include law in
private theorem begin_atoms (authenticated : registration.AuthenticatedInit) (handle : Nat)
    (before after : S × State) (ready : good before.1) (pendingSafe : PendingSafe before.2)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    atoms after.2 = atoms before.2 := by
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
    have safe := RegistrationNativePlatformPublicAdapterArchivalWordNoAtomDriver.begin service good law checks authenticated
      ⟨.ServerComplete accepted, word⟩ before middle ready pendingSafe called
    have history := begin_frame service checks authenticated (.ok ⟨.ServerComplete accepted, word⟩) before middle called
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] at continued
    have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service
      (.inl (.inr (.retain accepted))) middle (.ok (some handle), after) continued).2
    change after.2 = step (.inl (.inr (.retain accepted))) (.ok (some handle)) middle.2 at recorded
    rw [recorded, retain_atoms accepted (.ok (some handle)) middle.2 safe.2.2]
    unfold atoms
    rw [history]

include law in
private theorem query_ready
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before after : S × State) (ready : good before.1)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service query).run before)) :
    good after.1 :=
  law.preserved query before.1 ready (reply, after.1)
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before (reply, after) supported).1

include law in
private theorem afterAuthentication_atoms (authenticated : registration.AuthenticatedInit) (handle : Nat)
    (before after : S × State) (ready : good before.1) (pendingSafe : PendingSafe before.2)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    atoms after.2 = atoms before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  have readyMiddle := query_ready service good law (.inl (.inl .get)) before middle ready current called
  have pendingMiddle : PendingSafe middle.2 := unchanged ▸ pendingSafe
  split at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    cases RustM.ok.inj continued.1
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨⟨admitted, latest⟩, reserved, continued⟩ := continued
    have still := quiet_supported service (.inl (.inr .reserve)) (fun _ _ => rfl) middle latest admitted reserved
    have readyLatest := query_ready service good law (.inl (.inr .reserve)) middle latest readyMiddle admitted reserved
    have pendingLatest : PendingSafe latest.2 := still ▸ pendingMiddle
    cases admitted with
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff, Prod.mk.injEq] at continued
      cases RustM.ok.inj continued.1
    | true =>
      have actual := begin_atoms service good law checks authenticated handle latest after readyLatest pendingLatest continued
      simpa only [atoms, still, unchanged] using actual

include law in
private theorem afterPin_atoms (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (handle : Nat)
    (before after : S × State) (ready : good before.1)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    atoms after.2 = atoms before.2 := by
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
        have pendingNow : PendingSafe middle.2 := by
          intro root impossible
          simp only [recorded] at impossible
          cases impossible
        have readyMiddle := query_ready service good law (.inl (.inr (.authenticate pin packet))) before middle ready
          (.ok (events, .Accepted authenticated)) called
        have actual := afterAuthentication_atoms service good law checks authenticated handle middle after readyMiddle pendingNow continued
        simpa only [atoms, recorded] using actual

include law in
private theorem accept_atoms (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State) (ready : good before.1)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    atoms after.2 = atoms before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inr .pin)) (fun _ _ => rfl) before middle pin called
  have readyMiddle := query_ready service good law (.inl (.inr .pin)) before middle ready pin called
  have actual := afterPin_atoms service good law checks packet pin handle middle after readyMiddle continued
  simpa only [atoms, unchanged] using actual

include law in
theorem typedAccept_atoms (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State) (ready : good before.1)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    atoms after.2 = atoms before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨unitReply, latest⟩, ⟨⟨current, middle⟩, read, wrote⟩, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current read
  have readyMiddle := query_ready service good law (.inl (.inl .get)) before middle ready current read
  have still := quiet_supported service (.inl (.inl (.put {current with parsedAccepts := current.parsedAccepts + 1})))
    (fun _ _ => rfl) middle latest unitReply wrote
  have readyLatest := query_ready service good law (.inl (.inl (.put {current with parsedAccepts := current.parsedAccepts + 1})))
    middle latest readyMiddle unitReply wrote
  have actual := accept_atoms service good law checks packet handle latest after readyLatest continued
  simpa only [atoms, still, unchanged] using actual

include law in
theorem typedAccept_literal (packet : registration.InitPacket) (handle : Nat)
    (before after : S × State) (ready : good before.1)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧
      binding.context.packet = packet ∧ binding.root.word ≠ Word.atom ∧
      ∃ leaf : S, (.ok (some handle), after.1) ∈ support
        ((service (.inl (.inr (.retain binding.accepted)))).run leaf) := by
  obtain ⟨binding, retained, returned, packetEq, leaf⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf service checks packet handle before after supported
  refine ⟨binding, retained, returned, packetEq, ?_, leaf⟩
  intro atom
  have same := typedAccept_atoms service good law checks packet handle before after ready supported
  simp [atoms, retained, atom] at same

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open PqxdhKemIndCca
variable {I P : Type} {base : OracleSpec I}

/-- A later actual full Current typed Accept appends one literal-root binding for the exact input packet and returned native handle, with a genuine source retention leaf. Only the actual existing getter phase is supplied; pending-root presence and all local source/no-atom laws are derived internally. -/
theorem current_literal (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (packet : registration.InitPacket) (handle : Nat)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) × State)
    (ready : before.1.2.1.2.isSome)
    (supported : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧
      binding.context.packet = packet ∧ binding.root.word ≠ Word.atom ∧
      ∃ leaf, (.ok (some handle), after.1) ∈ support
        ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate
          (.inl (.inr (.retain binding.accepted)))).run leaf) :=
  typedAccept_literal _ _ (RegistrationNativePlatformPublicAdapterArchivalWordNoAtom.concrete_law setup ambient selected pairs publicKey challenge candidate)
    checks packet handle before after ready supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.typedAccept_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.typedAccept_atoms

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.typedAccept_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.typedAccept_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.current_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.current_literal

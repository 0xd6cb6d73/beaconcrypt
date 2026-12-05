-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending
/-! Same retained binding, exact completed root reply, and same-call Word descriptor under arbitrary root services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Context Root Binding step)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory (ModelState)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending (begin_pending_history)
variable {n : Nat} {I KemSK E P Cache S : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem receipt_quiet
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (unchanged : ∀ reply receipts, step query reply receipts = receipts)
    (before after : S × State) (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service query).run before)) :
    after.2 = before.2 := by
  have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before (reply, after) supported).2
  exact recorded.trans (unchanged reply before.2)

private theorem begin_receipt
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
  have unchanged := receipt_quiet service (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    have impossible : (agreement.AgreementEffect.Rejected .None) = .ServerComplete completed :=
      (congrArg (fun value => value.skeleton) (RustM.ok.inj continued.1)).symm.trans finished
    cases impossible
  · rw [← QueryImpl.simulateQ_compose] at continued
    have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.server_pending service checks current.server.control authenticated final completed middle after finished continued
    rw [unchanged] at actual
    exact actual

/-- A single receipt binding keeps its exact descriptor and reply at one chronological Word index. -/
def AppendedHistory (packet : registration.InitPacket) (handle : Nat)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State) : Prop :=
  ∃ binding : Binding, after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
    ∃ index, ∃ bound : index < after.1.1.2.2.length, after.1.1.2.2[index].original = binding.root.original ∧
      after.1.1.2.2[index].word = binding.root.word ∧ after.1.1.2.2[index].reply = .Some binding.accepted.root.bytes

/-- Actual successful retention appends one binding and preserves its own root callback and reply. -/
theorem begin_retained_joint (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (authenticated : registration.AuthenticatedInit) (context : Context) (handle : Nat)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (stored : before.2.context = some context)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    AppendedHistory context.packet handle before after := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
  cases result with
  | fail error => simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1
  | div => simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1
  | ok frame =>
    rcases frame with ⟨skeleton, word⟩
    cases skeleton
    all_goals try (solve | simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1)
    rename_i accepted
    obtain ⟨root, index, bound, pendingEq, original, recordedWord, reply⟩ := begin_pending_history setup checks ambient selected pairs publicKey challenge candidate exposed rootService authenticated
      ⟨.ServerComplete accepted, word⟩ accepted before middle rfl called
    have fields := begin_receipt (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
      checks authenticated ⟨.ServerComplete accepted, word⟩ accepted before middle rfl called
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] at continued
    change (.ok (some handle), after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
      (.inl (.inr (.retain accepted)))).run middle) at continued
    have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
      (.inl (.inr (.retain accepted))) middle (.ok (some handle), after) continued).2
    simp only [step, fields.2.1, stored, pendingEq] at recorded
    have historyPrefix := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_prefix setup ambient selected pairs publicKey challenge candidate exposed rootService
      (.inl (.inr (.retain accepted))) middle (.ok (some handle), after) continued
    have laterBound : index < after.1.1.2.2.length := Nat.lt_of_lt_of_le bound historyPrefix.length_le
    have same : after.1.1.2.2[index] = middle.1.1.2.2[index] := (historyPrefix.getElem bound).symm
    refine ⟨⟨context, root, accepted, handle⟩, ?_, rfl, rfl, index, laterBound, ?_, ?_, ?_⟩
    · rw [recorded, fields.2.2]
    · exact (congrArg (·.original) same).trans original
    · exact (congrArg (·.word) same).trans recordedWord
    · exact (congrArg (·.reply) same).trans reply

private theorem afterAuthentication_joint (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (authenticated : registration.AuthenticatedInit) (context : Context) (handle : Nat)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (stored : before.2.context = some context)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    AppendedHistory context.packet handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := receipt_quiet (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
    (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  split at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases RustM.ok.inj continued.1
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨⟨admitted, latest⟩, reserved, continued⟩ := continued
    have still := receipt_quiet (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
      (.inl (.inr .reserve)) (fun _ _ => rfl) middle latest admitted reserved
    cases admitted with
    | false => simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases RustM.ok.inj continued.1
    | true =>
      have contextNow : latest.2.context = some context := by rw [still, unchanged]; exact stored
      have actual := begin_retained_joint setup checks ambient selected pairs publicKey challenge candidate exposed rootService authenticated context handle latest after contextNow continued
      simpa only [AppendedHistory, still, unchanged] using actual

private theorem afterPin_joint (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (handle : Nat)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    AppendedHistory packet handle before after := by
  cases pin with
  | fail error => simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported; cases supported.1
  | div => simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported; cases supported.1
  | ok optional =>
    cases optional with
    | none => simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at supported; cases RustM.ok.inj supported.1
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨checked, middle⟩, called, continued⟩ := supported
      cases checked with
      | fail error => simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1
      | div => simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1
      | ok response =>
        rcases response with ⟨events, decision⟩
        cases decision
        all_goals try (solve | simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases RustM.ok.inj continued.1)
        rename_i authenticated
        have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
          (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
          (.inl (.inr (.authenticate pin packet))) before (.ok (events, .Accepted authenticated), middle) called).2
        simp only [step] at recorded
        have contextNow : middle.2.context = some ⟨packet, authenticated⟩ := by rw [recorded]
        have actual := afterAuthentication_joint setup checks ambient selected pairs publicKey challenge candidate exposed rootService authenticated ⟨packet, authenticated⟩ handle middle after contextNow continued
        simpa only [AppendedHistory, recorded] using actual

private theorem accept_joint (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (packet : registration.InitPacket) (handle : Nat)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    AppendedHistory packet handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, called, continued⟩ := supported
  have unchanged := receipt_quiet (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
    (.inl (.inr .pin)) (fun _ _ => rfl) before middle pin called
  have actual := afterPin_joint setup checks ambient selected pairs publicKey challenge candidate exposed rootService packet pin handle middle after continued
  simpa only [AppendedHistory, unchanged] using actual

/-- The complete actual typed Accept appends its own authenticated binding and exact same-run root reply. -/
theorem typedAccept_joint (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (packet : registration.InitPacket) (handle : Nat)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    AppendedHistory packet handle before after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨unitReply, latest⟩, ⟨⟨current, middle⟩, read, wrote⟩, continued⟩ := supported
  have unchanged := receipt_quiet (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
    (.inl (.inl .get)) (fun _ _ => rfl) before middle current read
  have still := receipt_quiet (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
    (.inl (.inl (.put {current with parsedAccepts := current.parsedAccepts + 1}))) (fun _ _ => rfl) middle latest unitReply wrote
  have actual := accept_joint setup checks ambient selected pairs publicKey challenge candidate exposed rootService packet handle latest after continued
  simpa only [AppendedHistory, still, unchanged] using actual

#guard_full_output_values typedAccept_joint includes [begin_retained_joint]
#guard_full_output_values begin_retained_joint includes [begin_pending_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_prefix, RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.AppendedHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.AppendedHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.begin_retained_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.begin_retained_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.typedAccept_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBinding.typedAccept_joint

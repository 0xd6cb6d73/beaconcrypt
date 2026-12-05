-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
/-! Exact pending receipt, root reply and chronological source occurrence under arbitrary root services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory (ModelState root_history)
variable {n : Nat} {I KemSK E P Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The private pending descriptor records exactly the actual supported root request and Word, independent of service behavior. -/
theorem pending_recorded (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (supported : (reply, after) ∈ support ((interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
      (.root request, word)).run before)) :
    after.2.pending = some ⟨request, word⟩ := by
  change (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks (.root request, word))).run before) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_source] at supported
  obtain ⟨_actual, _called, same⟩ := mem_support_map_peel _ _ supported
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreementAfter] using congrArg (fun value => value.2.2.pending) same

/-- The same actual completion simultaneously records its pending descriptor, Word occurrence and completed root reply. -/
theorem completion_pending (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (completed : agreement.ServerAgreement)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.RootKdf pending, word⟩)).run before))
    (finished : final.skeleton = .ServerComplete completed) :
    ∃ request, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.pending = some ⟨request, word⟩ ∧ after.1.1.2.2[index].original = request ∧
      after.1.1.2.2[index].word = word ∧ after.1.1.2.2[index].reply = .Some completed.root.bytes := by
  obtain ⟨request, reply, middle, requested, called, same, replyEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)
      checks pending word final completed before after supported finished
  have fixed := RegistrationNativePlatformPublicAdapterArchivalRootService.pending_fixed
    (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) request requested
  subst after
  have pendingEq := pending_recorded setup checks ambient selected pairs publicKey challenge candidate exposed rootService request word before middle reply called
  obtain ⟨index, bound, original, recordedWord, recordedReply⟩ :=
    root_history setup checks ambient selected pairs publicKey challenge candidate exposed rootService request word fixed before middle reply called
  exact ⟨request, index, bound, pendingEq, original, recordedWord, recordedReply.trans replyEq⟩

/-- The pending receipt and exact recorded root reply remain tied to the same completed agreement. -/
def Covered (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (state : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State) : Prop :=
  ∀ completed, frame.skeleton = .ServerComplete completed →
    ∃ root : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root, ∃ index, ∃ bound : index < state.1.1.2.2.length,
      state.2.pending = some root ∧ state.1.1.2.2[index].original = root.original ∧
      state.1.1.2.2[index].word = root.word ∧ state.1.1.2.2[index].reply = .Some completed.root.bytes

/-- Each actual agreement step preserves or establishes this exact pending/history correspondence. -/
theorem step_covered (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (initial final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (prior : Covered initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)).run before)) : Covered final after := by
  intro completed finished
  have localSupport : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial) := by
    apply OracleComp.support_simulateQ_run'_subset (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed)) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨(.ok final, after), supported, rfl⟩
  rcases RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.word_predecessor candidate initial final completed finished localSupport with root | terminal
  · obtain ⟨pending, phase⟩ := root
    rcases initial with ⟨skeleton, word⟩
    dsimp only at phase
    subst skeleton
    obtain ⟨request, index, bound, pendingEq, original, recordedWord, reply⟩ := completion_pending setup checks ambient selected pairs publicKey challenge candidate exposed rootService pending word final completed before after supported finished
    exact ⟨⟨request, word⟩, index, bound, pendingEq, original, recordedWord, reply⟩
  · rcases initial with ⟨skeleton, word⟩
    dsimp only at terminal
    subst skeleton
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    have states : after = before := congrArg Prod.snd supported
    rw [states]
    exact prior completed rfl

/-- All remaining agreement-driver steps retain this exact occurrence. -/
theorem drive_covered (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (fuel : Nat)
    (initial final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (prior : Covered initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)).run before)) : Covered final after := by
  induction fuel generalizing initial final before after with
  | zero => simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; exact prior
  | succ fuel ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
    cases result with
    | fail error => simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1
    | div => simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued; cases continued.1
    | ok next =>
      exact ih next final middle after
        (step_covered setup checks ambient selected pairs publicKey challenge candidate exposed rootService initial next before middle prior called) continued

/-- The actual fresh entry derives its exact pending descriptor and root reply from its initial source state. -/
theorem server_pending_history (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (completed : agreement.ServerAgreement)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (finished : final.skeleton = .ServerComplete completed)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control .Fresh authenticated)).run before)) :
    ∃ root : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.pending = some root ∧ after.1.1.2.2[index].original = root.original ∧ after.1.1.2.2[index].word = root.word ∧
      after.1.1.2.2[index].reply = .Some completed.root.bytes := by
  obtain ⟨initial, started⟩ := BeaconcryptCore.PanicFreedom.KeyAgreement.begin_server_agreement_total control .Fresh authenticated
  have prior : Covered ⟨initial, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before := by
    intro accepted impossible
    rw [(BeaconcryptCore.Refinement.KeyAgreement.server_entry_refines control authenticated).2] at started
    simp only [agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, bind_tc_ok] at started
    cases RustM.ok.inj (started.trans (congrArg RustM.ok impossible))
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordEntry.server, started,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  exact drive_covered setup checks ambient selected pairs publicKey challenge candidate exposed rootService 9 _ final before after prior supported completed finished

/-- The replay-checked Server entry retains the completed root reply on its actual successful branch. -/
theorem begin_pending_history (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (authenticated : registration.AuthenticatedInit) (final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (completed : agreement.ServerAgreement)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (finished : final.skeleton = .ServerComplete completed)
    (supported : (.ok final, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    ∃ root : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.pending = some root ∧ after.1.1.2.2[index].original = root.original ∧ after.1.1.2.2[index].word = root.word ∧
      after.1.1.2.2[index].reply = .Some completed.root.bytes := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, _called, continued⟩ := supported
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
    have impossible : (agreement.AgreementEffect.Rejected .None) = .ServerComplete completed :=
      (congrArg (fun value => value.skeleton) (RustM.ok.inj continued.1)).symm.trans finished
    cases impossible
  · rw [← QueryImpl.simulateQ_compose] at continued
    exact server_pending_history setup checks ambient selected pairs publicKey challenge candidate exposed rootService current.server.control authenticated final completed middle after finished continued

#guard_full_output_values begin_pending_history includes [server_pending_history]
#guard_full_output_values server_pending_history includes [drive_covered]
#guard_full_output_values drive_covered includes [step_covered]
#guard_full_output_values step_covered includes [completion_pending, RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.word_predecessor]
#guard_full_output_values completion_pending includes [pending_recorded, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.root_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.pending_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.pending_recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.completion_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.completion_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.Covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.step_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.step_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.drive_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.drive_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.server_pending_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.server_pending_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.begin_pending_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.begin_pending_history

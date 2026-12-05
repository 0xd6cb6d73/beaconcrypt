-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
/-! Exact pending receipt, root reply and chronological source occurrence under arbitrary root services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory (ModelState root_history)
variable {n : Nat} {I KemSK E P Cache S : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The literal completing RootKdf step cannot change the symbolic Word it carries. -/
theorem root_step_word (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (pending : agreement.RootKdfPending)
    (word : RegistrationNativeSecretWord.Word) (final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before after : S × State)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks service)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.RootKdf pending, word⟩)).run before)) : final.word = word := by
  let actual := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  obtain ⟨request, requested, _input, _info⟩ := BeaconcryptCore.Refinement.KeyAgreement.root_request_refines actual
  change actual.request = .ok request at requested
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, actual, requested,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, same⟩ := supported
  have advanceEq := (congrArg Prod.fst same).symm
  change (fun skeleton => (⟨skeleton, word⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)) <$> actual.resume reply = .ok final at advanceEq
  cases result : actual.resume reply with
  | fail error => rw [result] at advanceEq; cases advanceEq
  | div => rw [result] at advanceEq; cases advanceEq
  | ok effect =>
    rw [result] at advanceEq
    change RustM.ok (⟨effect, word⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) = RustM.ok final at advanceEq
    exact (congrArg RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame.word (RustM.ok.inj advanceEq)).symm

/-- The pending receipt and exact recorded root reply remain tied to the same completed agreement. -/
def WordCovered (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (state : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State) : Prop :=
  ∀ completed, frame.skeleton = .ServerComplete completed →
    ∃ root : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root, ∃ index, ∃ bound : index < state.1.1.2.2.length,
      state.2.pending = some root ∧ root.word = frame.word ∧ state.1.1.2.2[index].original = root.original ∧
      state.1.1.2.2[index].word = root.word ∧ state.1.1.2.2[index].reply = .Some completed.root.bytes

/-- Each actual agreement step preserves or establishes this exact pending/history correspondence. -/
theorem step_word_covered (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (initial final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (prior : WordCovered initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)).run before)) : WordCovered final after := by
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
    obtain ⟨request, index, bound, pendingEq, original, recordedWord, reply⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.completion_pending setup checks ambient selected pairs publicKey challenge candidate exposed rootService pending word final completed before after supported finished
    have sameWord := root_step_word _ checks pending word final before after supported
    exact ⟨⟨request, word⟩, index, bound, pendingEq, sameWord.symm, original, recordedWord, reply⟩
  · rcases initial with ⟨skeleton, word⟩
    dsimp only at terminal
    subst skeleton
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    have states : after = before := congrArg Prod.snd supported
    have frameEq : final = ⟨.ServerComplete completed, word⟩ := (RustM.ok.inj (congrArg Prod.fst supported))
    subst final
    rw [states]
    exact prior completed rfl

/-- All remaining agreement-driver steps retain this exact occurrence. -/
theorem drive_word_covered (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (rootService : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (fuel : Nat)
    (initial final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (prior : WordCovered initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)).run before)) : WordCovered final after := by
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
        (step_word_covered setup checks ambient selected pairs publicKey challenge candidate exposed rootService initial next before middle prior called) continued

/-- The actual fresh entry derives its exact pending descriptor and root reply from its initial source state. -/
theorem server_pending_word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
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
      after.2.pending = some root ∧ root.word = final.word ∧ after.1.1.2.2[index].original = root.original ∧ after.1.1.2.2[index].word = root.word ∧
      after.1.1.2.2[index].reply = .Some completed.root.bytes := by
  obtain ⟨initial, started⟩ := BeaconcryptCore.PanicFreedom.KeyAgreement.begin_server_agreement_total control .Fresh authenticated
  have prior : WordCovered ⟨initial, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before := by
    intro accepted impossible
    rw [(BeaconcryptCore.Refinement.KeyAgreement.server_entry_refines control authenticated).2] at started
    simp only [agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, bind_tc_ok] at started
    cases RustM.ok.inj (started.trans (congrArg RustM.ok impossible))
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordEntry.server, started,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at supported
  exact drive_word_covered setup checks ambient selected pairs publicKey challenge candidate exposed rootService 9 _ final before after prior supported completed finished

/-- The replay-checked Server entry retains the completed root reply on its actual successful branch. -/
theorem begin_pending_word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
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
      after.2.pending = some root ∧ root.word = final.word ∧ after.1.1.2.2[index].original = root.original ∧ after.1.1.2.2[index].word = root.word ∧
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
    exact server_pending_word setup checks ambient selected pairs publicKey challenge candidate exposed rootService current.server.control authenticated final completed middle after finished continued


#guard_full_output_values begin_pending_word includes [server_pending_word]
#guard_full_output_values server_pending_word includes [drive_word_covered]
#guard_full_output_values drive_word_covered includes [step_word_covered]
#guard_full_output_values step_word_covered includes [root_step_word, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPending.completion_pending, RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.word_predecessor]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.root_step_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.root_step_word
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.WordCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.WordCovered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.step_word_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.step_word_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.drive_word_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.drive_word_covered
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.server_pending_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.server_pending_word
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.begin_pending_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.begin_pending_word

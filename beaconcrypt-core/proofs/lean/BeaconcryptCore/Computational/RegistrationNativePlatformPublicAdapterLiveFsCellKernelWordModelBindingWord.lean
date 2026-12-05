-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord
/-! Same retained binding, exact completed root reply, and same-call Word descriptor under arbitrary root services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBindingWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Context Root Binding step)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory (ModelState)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord (begin_pending_word)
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


/-- The retained Binding and the completed source Frame carry the same Word on this one supported begin/retain execution. -/
theorem begin_retained_word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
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
    ∃ (binding : Binding) (frame : Frame) (middle : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State),
      after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context = context ∧
      binding.root.word = frame.word ∧ frame.skeleton = .ServerComplete binding.accepted ∧
      (.ok frame, middle) ∈ support ((simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootService exposed))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before) := by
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
    obtain ⟨root, index, bound, pendingEq, wordEq, original, recordedWord, reply⟩ := begin_pending_word setup checks ambient selected pairs publicKey challenge candidate exposed rootService authenticated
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
    refine ⟨⟨context, root, accepted, handle⟩, ⟨.ServerComplete accepted, word⟩, middle, ?_, rfl, rfl, wordEq, rfl, called⟩
    rw [recorded, fields.2.2]

#guard_full_output_values begin_retained_word includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelPendingWord.begin_pending_word, RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBindingWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBindingWord.begin_retained_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBindingWord.begin_retained_word

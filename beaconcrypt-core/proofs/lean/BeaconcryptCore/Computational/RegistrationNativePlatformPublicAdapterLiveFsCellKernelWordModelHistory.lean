-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordHistory
/-! Exact same-call Word-root completion history for arbitrary RootModel root services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation)
variable {n : Nat} {I KemSK E P Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

abbrev ModelState := RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)

/-- Actual source root service records the exact request, Word and returned reply at one chronological index. -/
theorem root_history (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (supported : (reply, after) ∈ support ((interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)
      (.root request, word)).run before)) :
    ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.1.1.2.2[index].original = request ∧ after.1.1.2.2[index].word = word ∧ after.1.1.2.2[index].reply = reply := by
  change (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed))
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks (.root request, word))).run before) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_source] at supported
  obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨put, ⟨_get, _getCalled, _putCalled⟩, rootCalled⟩ := called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at rootCalled
  obtain ⟨rootResult, _, equal⟩ := rootCalled
  have stateEq : after.1 = actual.2 := congrArg (fun value => value.2.1) same
  have replyEq : reply = actual.1 := congrArg Prod.fst same
  cases equal
  let entry : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK :=
    ⟨(put.2.1.1, put.2.1.2.1), request, word, rootResult.1⟩
  have present : entry ∈ after.1.1.2.2 := by
    rw [stateEq]
    simp [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, entry]
  obtain ⟨index, bound, sameEntry⟩ := List.mem_iff_getElem.mp present
  exact ⟨index, bound, congrArg (·.original) sameEntry, congrArg (·.word) sameEntry,
    (congrArg (·.reply) sameEntry).trans replyEq.symm⟩


/-- A completed Server root is the exact reply to its same-run RootModel callback, for any root service. -/
theorem completion_history (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (final : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (completed : agreement.ServerAgreement)
    (before after : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (supported : (.ok final, after) ∈ support ((simulateQ (interpretation checks
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed))
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.RootKdf pending, word⟩)).run before))
    (finished : final.skeleton = .ServerComplete completed) :
    ∃ request, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.1.1.2.2[index].original = request ∧ after.1.1.2.2[index].word = word ∧
      after.1.1.2.2[index].reply = .Some completed.root.bytes := by
  obtain ⟨request, reply, middle, requested, called, same, replyEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)
      checks pending word final completed before after supported finished
  have fixed := RegistrationNativePlatformPublicAdapterArchivalRootService.pending_fixed
    (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) request requested
  subst after
  obtain ⟨index, bound, original, recordedWord, recordedReply⟩ :=
    root_history setup checks ambient selected pairs publicKey challenge candidate exposed root request word fixed before middle reply called
  exact ⟨request, index, bound, original, recordedWord, recordedReply.trans replyEq⟩


/-- Every arbitrary-root model query updates the actual Word history by the literal source rule. -/
theorem query_history (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache))
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed query).run before)) :
    result.2.1.2.2 = RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance (before.1.1, before.1.2.1) query result.1 before.1.2.2 := by
  rcases query with ambientQuery | ((ordinary | rootQuery) | publicQuery)
  case inr.inl.inr =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    rfl
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history
      setup ambient selected pairs publicKey challenge candidate exposed _ before.1 actual called

/-- Receipt-instrumented actual RootModel queries preserve the earlier history prefix. -/
theorem query_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × (ModelState (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × State))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed) query).run before)) :
    before.1.1.2.2 <+: result.2.1.1.2.2 := by
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed) query before result supported
  have history := query_history setup ambient selected pairs publicKey challenge candidate exposed root query before.1 (result.1, result.2.1) actual.1
  rw [history]
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance_prefix (before.1.1.1, before.1.1.2.1) query result.1 before.1.1.2.2

#guard_full_output_values query_prefix includes [query_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance_prefix]
#guard_full_output_values query_history includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history]
#guard_full_output_values completion_history includes [root_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordCompletion.root_step]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.ModelState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.ModelState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.root_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.root_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.completion_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.completion_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_prefix

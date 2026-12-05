-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordAdmission
/-! Successful actual Server Accepts retain their original Word descriptor and a chronological same-run read occurrence. The selected mode is identified from executable definitions; no caller source equality is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The selected exposed mode is exactly the original concrete early Word source. -/
theorem selected_service (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate true =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate := by
  funext query
  rcases query with ambientQuery | ((ordinary | root) | publicQuery)
  all_goals try rfl
  rcases ordinary with otherQuery | (poolQuery | key)
  all_goals rfl

open RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding (WordState ActualState)

/-- Actual successful Accept links its precise retained token and accepted agreement to an admitted same-run WordRead position. -/
theorem typedAccept_binding (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (handle : Nat)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (after : ActualState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before))) :
    ∃ extended : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State,
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding,
      (.ok (some handle), extended) ∈ support ((simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, ⟨none, none, []⟩)) ∧
      after = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.1 ∧
      extended.2.retained = [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted binding.root.original ∧
      (∃ leaf : WordState (n := n) (source := source) (P := P) (KemSK := KemSK),
        (.ok (some handle), extended.1) ∈ support
          ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate
            (.inl (.inr (.retain binding.accepted)))).run leaf)) ∧
      ∃ index, ∃ bound : index < extended.1.2.2.length,
        (extended.1.2.2[index]).original = binding.root.original ∧ (extended.1.2.2[index]).word = binding.root.word := by
  obtain ⟨extended, _priorBinding, called, _priorAppend, _priorHandle, _priorPacket, projected⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.typedAccept_supported setup ambient selected pairs publicKey challenge candidate
      checks packet handle before ⟨none, none, []⟩ after supported
  obtain ⟨binding, appended, handleEq, packetEq, leaf, retained⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
      checks packet handle (before, ⟨none, none, []⟩) extended called
  have present : binding ∈ extended.2.retained := by simpa only [appended, List.nil_append] using List.mem_singleton_self binding
  have admitted := (typedAccept_descriptors
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
    checks packet before (.ok (some handle), extended) called).2 binding present
  have coverage := program_covered setup ambient selected pairs publicKey challenge candidate true
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)
    (before, ⟨none, none, []⟩) (empty_covered before.2.2) (.ok (some handle), extended)
    (by simpa only [selected_service] using called)
  have captured := coverage.2 binding present admitted.2
  obtain ⟨index, bound, originalEq, wordEq⟩ := hasRoot_index extended.1.2.2 binding.root captured
  exact ⟨extended, binding, called, projected, by simpa only [List.nil_append] using appended,
    handleEq, packetEq, admitted, ⟨leaf, retained⟩, index, bound, originalEq, wordEq⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.selected_service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.selected_service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_binding

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_binding includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.typedAccept_supported,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_descriptors, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_covered, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.selected_service, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_index]

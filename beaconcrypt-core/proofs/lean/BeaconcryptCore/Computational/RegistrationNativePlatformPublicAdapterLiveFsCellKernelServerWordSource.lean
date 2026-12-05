-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent
/-! The actual mode-dependent Word provider updates its chronological root history by the same query and reply as the pending/retained receipt observer. Supported provenance follows actual callbacks and arbitrary adaptive continuations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead WordBase wordTrace)
variable {I KemSK T : Type} {base : OracleSpec I}

/-- The actual instrumented primitive changes history by its literal original descriptor and exact query reply. -/
theorem primitive_history (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic
      setup other selected pairs publicKey challenge candidate query).run before)) :
    result.2.2.2 = wordTrace (before.1, before.2.1) query result.1 before.2.2 := by
  obtain ⟨actual, called, rfl⟩ := mem_support_map_peel _ _ supported
  rfl

/-- The actual instrumented primitive changes history by its literal original descriptor and exact query reply. -/
theorem mode_primitive_history (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic
      setup other selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.2.2 = wordTrace (before.1, before.2.1) query result.1 before.2.2 := by
  rcases query with (otherQuery | (poolQuery | key)) | root
  all_goals try exact primitive_history setup other selected pairs publicKey challenge candidate _ before result supported
  cases exposed
  all_goals try exact primitive_history setup other selected pairs publicKey challenge candidate _ before result supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic, Bool.false_eq_true, ite_false,
    StateT.run_lift, bind_pure_comp] at supported
  obtain ⟨actual, called, rfl⟩ := mem_support_map_peel _ _ supported
  rfl

variable {n : Nat} {E P : Type} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)

/-- Every actual Current callback updates chronological history with the same literal query/reply rule as the receipts. -/
theorem query_history (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
        (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup ambient selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.2.2 = advance (before.1, before.2.1) query result.1 before.2.2 := by
  rcases query with ambientQuery | ((ordinary | root) | publicQuery)
  case inr.inl.inr =>
    exact mode_primitive_history setup (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
      selected pairs publicKey challenge candidate exposed (.inr root) before result supported
  case inr.inl.inl =>
    exact mode_primitive_history setup (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
      selected pairs publicKey challenge candidate exposed (.inl ordinary) before result supported
  case inl =>
    obtain ⟨actual, called, rfl⟩ := mem_support_map_peel _ _ supported
    rfl
  case inr.inr =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic, StateT.run_pure,
      mem_support_pure_iff] at supported
    cases supported
    rfl

open RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding (WordState)

/-- Actual receipt and mode-history updates preserve descriptor coverage in the same supported transition. -/
theorem query_covered (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (covered : Covered before.1.2.2 before.2)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
        setup ambient selected pairs publicKey challenge candidate exposed) query).run before)) :
    Covered result.2.1.2.2 result.2.2 := by
  have called := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
    query before result supported
  have history := query_history setup ambient selected pairs publicKey challenge candidate exposed query before.1
    (result.1, result.2.1) called.1
  dsimp only at history
  simpa only [history, called.2] using
    step_covered (before.1.1, before.1.2.1) query result.1 before.1.2.2 before.2 covered

/-- Arbitrary adaptive internal continuations preserve pending and retained same-run descriptor coverage. -/
theorem program_covered (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (covered : Covered before.1.2.2 before.2)
    (result : Value ×
      (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
        setup ambient selected pairs publicKey challenge candidate exposed)) work).run before)) :
    Covered result.2.1.2.2 result.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed))
    (fun state => Covered state.1.2.2 state.2)
    (fun query state prior reached supported => query_covered setup ambient selected pairs publicKey challenge candidate exposed query state prior reached supported)
    work before covered result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.primitive_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.primitive_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.mode_primitive_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.mode_primitive_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_covered

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.primitive_history includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.mode_primitive_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.primitive_history]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.mode_primitive_history]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_covered includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.step_covered,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_covered includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_covered]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step]

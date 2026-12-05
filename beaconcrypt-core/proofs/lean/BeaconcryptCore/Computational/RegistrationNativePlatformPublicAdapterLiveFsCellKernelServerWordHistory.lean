-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordSource
/-! The actual mode callbacks only append private root reads. Thus an already-captured chronological occurrence keeps the same complete read and index after arbitrary intervening adaptive queries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordBase WordRead wordTrace)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Spec State)
variable {n : Nat} {KemSK E T : Type} {source : RegistrationNativeMldsa.Source}

/-- Each literal update preserves the entire previous chronological history as a prefix. -/
theorem advance_prefix (before : WordBase (T := T) (KemSK := KemSK))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (past : List (WordRead T KemSK)) : past <+: advance before query reply past := by
  rcases query with ambientQuery | ((ordinary | root) | publicQuery)
  all_goals try exact List.prefix_refl past
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed root.1
  · simpa only [advance, wordTrace, fixed, ite_true] using
      List.prefix_append past [⟨before, root.1, root.2, reply⟩]
  · simpa only [advance, wordTrace, fixed, ite_false] using List.prefix_refl past

variable {I P : Type} {base : OracleSpec I}
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding (WordState)

/-- The actual observed mode callback keeps all previous private root reads in order. -/
theorem query_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
        setup ambient selected pairs publicKey challenge candidate exposed) query).run before)) :
    before.1.2.2 <+: result.2.1.2.2 :=
  let actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
    query before result supported
  (query_history setup ambient selected pairs publicKey challenge candidate exposed query before.1
    (result.1, result.2.1) actual.1).symm ▸
      advance_prefix (before.1.1, before.1.2.1) query result.1 before.1.2.2

/-- Arbitrary actual adaptive continuations preserve the whole previous root-read prefix. -/
theorem program_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value ×
      (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
        setup ambient selected pairs publicKey challenge candidate exposed)) work).run before)) :
    before.1.2.2 <+: result.2.1.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed))
    (fun state => before.1.2.2 <+: state.1.2.2)
    (fun query state prior reached called => prior.trans
      (query_prefix setup ambient selected pairs publicKey challenge candidate exposed query state reached called))
    work before (List.prefix_refl before.1.2.2) result supported

/-- A captured occurrence keeps the identical complete WordRead at the same chronological index after arbitrary actual queries. -/
theorem program_index (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    {Value : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
      RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value ×
      (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (index : Nat) (bound : index < before.1.2.2.length)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
        setup ambient selected pairs publicKey challenge candidate exposed)) work).run before)) :
    ∃ laterBound : index < result.2.1.2.2.length, result.2.1.2.2[index] = before.1.2.2[index] :=
  let priorHistory :=  program_prefix setup ambient selected pairs publicKey challenge candidate exposed work before result supported
  ⟨Nat.lt_of_lt_of_le bound priorHistory.length_le, (priorHistory.getElem bound).symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_index

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_prefix includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_history, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_prefix includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.query_prefix]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_index includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.program_prefix]

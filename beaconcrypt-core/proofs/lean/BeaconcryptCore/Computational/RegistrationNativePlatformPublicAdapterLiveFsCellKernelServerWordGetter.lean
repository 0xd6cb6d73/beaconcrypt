-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordBinding
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordFsLink
/-! The first matching selected getter is identified by its actual request and private phase, not by equality of returned root bytes. The source reply, complete Native/P state, pool and ordered WordRead history are retained jointly. The global FS source path must derive this local phase at the selected Accept. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)

/-- The actual first matching full Current getter can return only this challenge and atom; the complete native state, pool and prior root history remain exact. Its ignored 32-byte source sample remains in the executable service. -/
theorem first_getter (before : WordState) (result : (MlKem768Ciphertext × Word) × WordState)
    (unused : before.2.1.2 = none)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic
      setup ambient selected pairs publicKey challenge candidate
      (.inr (.inl (.inl (.inr (.inr publicKey)))))).run before)) :
    result = ((challenge, Word.atom), (before.1, ((before.2.1.1, some challenge), before.2.2))) := by
  change result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup
    (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate
    (.inl (.inr (.inr publicKey)))).run before) at called
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic, StateT.run, Functor.map_map] at called
  obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  simp only [RegistrationNativeSecretWordKemEarly.early, unused, ite_true, pure_bind,
    mem_support_bind_iff, mem_support_pure_iff] at sampled
  exact let ⟨_dummy, _drawn, same⟩ := sampled
    same ▸ rfl

/-- The observed live route uses that same exposed Current getter, with exact complete poststate. -/
theorem first_mode_getter (before : WordState) (result : (MlKem768Ciphertext × Word) × WordState)
    (unused : before.2.1.2 = none)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup ambient selected pairs publicKey challenge candidate true
      (.inr (.inl (.inl (.inr (.inr publicKey)))))).run before)) :
    result = ((challenge, Word.atom), (before.1, ((before.2.1.1, some challenge), before.2.2))) :=
  first_getter setup ambient selected pairs publicKey challenge candidate before result unused
    (by simpa only [selected_service] using called)

#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic includes [
  RegistrationNativeSecretWordKemEarly.early, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
#guard_full_output_values RegistrationNativeSecretWordKemEarly.early includes [uniformSample]
#guard_full_output_values first_mode_getter includes [first_getter, selected_service]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.first_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.first_getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.first_mode_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.first_mode_getter

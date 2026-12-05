-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel
/-! Actual KEM pool/getter operations preserve the complete unrelated Native/platform state in both ordinary and selected modes. This local provider frame is independent of root implementations and is not a secrecy or freshness assertion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernelNative
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (State)
variable {I KemSK T : Type} {base : OracleSpec I}
abbrev KemSpec (KemSK : Type) := RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK + RegistrationNativeSecretWordKemInterface.WordEncapSpec

theorem kem (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (KemSpec KemSK).Domain) (before : State (T := T) (KemSK := KemSK))
    (result : (KemSpec KemSK).Range query × State (T := T) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic
        setup other selected pairs publicKey challenge candidate exposed (.inl (.inr query))).run before)) :
    result.2.1 = before.1 := by
  cases query with
  | inl pool =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
        StateT.run, Functor.map_map, support_map] at supported
      obtain ⟨actual, _called, same⟩ := supported
      cases same
      rfl
  | inr key =>
      cases exposed with
      | false =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
            Bool.false_eq_true, ite_false, StateT.run_lift, bind_pure_comp, support_map] at supported
          obtain ⟨actual, _called, same⟩ := supported
          cases same
          rfl
      | true =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic, ite_true,
            RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
            RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
            StateT.run, Functor.map_map, support_map] at supported
          obtain ⟨actual, _called, same⟩ := supported
          cases same
          rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernelNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernelNative.kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernelNative.kem

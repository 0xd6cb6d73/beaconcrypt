-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
/-! The word KEM pool reveal is coupled to the actual pool reveal with the original reply and complete projected state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeReveal
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (State project)
variable {I KemSK T : Type} {base : OracleSpec I}
/-- A word-pool reveal returns the same optional secret and projected complete state as the actual pool reveal, in either selection mode. -/
theorem reveal_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (handle : Nat) (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (result.1, project setup.hmac candidate result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic setup other selected pairs publicKey challenge candidate exposed
        (.inl (.inr (.inl (.reveal handle))))).run before =
      (RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual setup other selected pairs publicKey challenge candidate exposed
        (.inl (.inr (.inl (.reveal handle))))).run (project setup.hmac candidate before) := by
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalQuery,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalReply] using
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.query_source setup other selected pairs publicKey challenge candidate exposed
      (.inl (.inr (.inl (.reveal handle)))) before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeReveal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeReveal.reveal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeReveal.reveal_source

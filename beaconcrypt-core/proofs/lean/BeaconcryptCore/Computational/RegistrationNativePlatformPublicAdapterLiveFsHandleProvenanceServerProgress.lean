-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceProgress
/-! The actual Server agreement driver preserves pinned chronology and exact ordered root observations through both masked root callbacks and ordinary source effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {I Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat)

theorem server_query_progress (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index query).run before)) :
    ReceiptProgress index before result.2 := by
  cases query with
  | inl selectedRoot =>
      rw [server_driver_root_run setup checks representation seed selected pairs publicKey challenge exposed index selectedRoot before] at supported
      have actual := program_progress setup.hmac index selectedRoot
        (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) result supported
      exact ⟨actual.chronology, actual.appended⟩
  | inr old =>
      simp only [serverDriverH, lift_observed_run, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      exact receiptProgress_frame index before _
        (server_old_frame setup checks representation seed selected pairs publicKey challenge exposed old before.2 actual first) rfl

theorem server_program_progress
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index) work).run before)) :
    ReceiptProgress index before result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ receiptProgress_refl index before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact receiptProgress_trans index before actual.2 result.2
        (server_query_progress setup checks representation seed selected pairs publicKey challenge exposed index query before actual first)
        (ih actual.1 actual.2 result rest)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_query_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_query_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_program_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_program_progress

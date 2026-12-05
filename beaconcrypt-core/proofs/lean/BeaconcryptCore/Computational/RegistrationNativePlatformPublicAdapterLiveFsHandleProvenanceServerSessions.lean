-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceRetention
/-! The actual root and ordinary agreement driver leaves preserve the pre-existing token list. New one-use token slots are created only by the subsequent replay-aware retention operation. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem leaf_sessions (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨sampled, _sampled, rfl⟩ := supported
    rfl
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    subst result
    rfl


variable {I Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat)

theorem server_query_sessions (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index query).run before)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  cases query with
  | inl selectedRoot =>
    rw [server_driver_root_run setup checks representation seed selected pairs publicKey challenge exposed index selectedRoot before] at supported
    simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨leaf, first, rfl⟩ := supported
    exact leaf_sessions setup.hmac index _ selectedRoot.2
      ((maskNativeH before.2.1.1, before.2.1.2), before.2.2) leaf first
  | inr old =>
    simp only [serverDriverH, lift_observed_run, support_map] at supported
    obtain ⟨actual, first, rfl⟩ := supported
    exact (server_old_frame setup checks representation seed selected pairs publicKey challenge exposed old before.2 actual first).sessions


theorem server_program_sessions
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index) work).run before)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    exact supported.symm ▸ rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, first, rest⟩ := supported
    exact (ih actual.1 actual.2 result rest).trans
      (server_query_sessions setup checks representation seed selected pairs publicKey challenge exposed index query before actual first)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_query_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_query_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_program_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_program_sessions

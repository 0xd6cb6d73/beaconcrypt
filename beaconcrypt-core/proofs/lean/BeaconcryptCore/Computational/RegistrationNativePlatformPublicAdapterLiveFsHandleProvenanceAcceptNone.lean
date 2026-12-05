-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceRetainNone
/-! Only the actual retained Server completion can allocate a token. The original native, rejected, Beacon, failure and divergence continuations preserve the old Server slots under their unchanged no-token replies. -/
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

variable (reserve : StateT P ProbComp Bool)

theorem accept_finish_none
    (entry : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
        ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry)).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  cases entry with
  | ok outcome =>
      cases outcome with
      | native frame =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
            simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
          exact supported.symm ▸ rfl
      | completed word completion =>
          cases completion with
          | server ready =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_spec_query, QueryImpl.compose,
                RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
                acceptHandlerH, lift_observed_run, support_map] at supported
              obtain ⟨actual, first, rfl⟩ := supported
              exact retain_none_sessions ready before.2 actual first noToken
          | rejected aborted | beacon ready =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
              exact supported.symm ▸ rfl
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ rfl

theorem accept_client_none (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
        ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨entry, first, rest⟩ := supported
  have finished := accept_finish_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
    entry.1 entry.2 result rest noToken
  rw [accept_driver_channel] at first
  exact finished.trans (server_program_sessions setup checks representation seed selected pairs publicKey challenge exposed index
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated) before entry first)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_finish_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_client_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_client_none

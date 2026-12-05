-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceAcceptNone
/-! The literal Current replay and reservation controller preserves all previous Server slots when its actual reply decodes to no token. Both original replay views and the stateful reservation remain in order. -/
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

variable {I Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat)

variable (reserve : StateT P ProbComp Bool)

attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "currentH" => acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
local notation "OState" => List (Option Handle) × StateH n source P KemSK
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (begin afterAuthentication)

theorem current_retained_none (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState)
    (supported : result ∈ support ((simulateQ currentH
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  rw [← QueryImpl.simulateQ_compose] at supported
  exact accept_client_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
    control status authenticated before result supported noToken

theorem current_begin_none (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState)
    (supported : result ∈ support ((simulateQ currentH (begin authenticated)).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  simp only [begin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨view, first, rest⟩ := supported
  have framed := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .view before view first
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    exact rest.symm ▸ framed.2.sessions
  · exact (current_retained_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
      view.1.control .Fresh authenticated view.2 result rest noToken).trans framed.2.sessions

theorem current_after_authentication_none (authenticated : registration.AuthenticatedInit) (before : OState)
    (result : RustM (Option Nat) × OState)
    (supported : result ∈ support ((simulateQ currentH (afterAuthentication authenticated)).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  simp only [afterAuthentication, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨view, first, rest⟩ := supported
  have viewFrame := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
    .view before view first
  split at rest
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    exact rest.symm ▸ viewFrame.2.sessions
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨reserved, second, last⟩ := rest
    have reserveFrame := current_boundary_frame setup checks representation seed selected pairs publicKey challenge exposed index reserve
      .reserve view.2 reserved second
    split at last
    · exact ((current_begin_none setup checks representation seed selected pairs publicKey challenge exposed index reserve
        authenticated reserved.2 result last noToken).trans reserveFrame.2.sessions).trans viewFrame.2.sessions
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at last
      exact last.symm ▸ (reserveFrame.2.sessions.trans viewFrame.2.sessions)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_retained_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_retained_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_begin_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_begin_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_authentication_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_after_authentication_none

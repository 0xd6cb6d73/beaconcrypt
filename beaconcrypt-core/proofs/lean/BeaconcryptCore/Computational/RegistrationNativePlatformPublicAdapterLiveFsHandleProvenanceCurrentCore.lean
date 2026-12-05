-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceAcceptClient
/-! Successful token provenance transports through the actual Current side frames without changing its root occurrence, token index or optional stored reference. -/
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
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

def TokenReceipt (before after : List (Option Handle) × StateH n source P KemSK) (token : Nat) : Prop :=
  ∃ (word : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server),
    ServerReceipt before after word ready ∧ token = before.2.1.1.server.sessions.length ∧
    after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready]

theorem tokenReceipt_before_frame (before middle after : List (Option Handle) × StateH n source P KemSK) (token : Nat)
    (observed : middle.1 = before.1) (frame : ReferenceFrame before.2 middle.2)
    (actual : TokenReceipt middle after token) : TokenReceipt before after token := by
  simpa only [TokenReceipt, ServerReceipt, observed, frame.reads, frame.sessions] using actual

variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat) (reserve : StateT P ProbComp Bool)

theorem server_side_observed
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverSideH setup reserve query).run before)) : result.2.1 = before.1 := by
  cases query <;> simp only [serverSideH, lift_observed_run, support_map] at supported <;>
    obtain ⟨actual, _first, rfl⟩ := supported <;> rfl


theorem current_boundary_frame
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary query)).run before)) :
    result.2.1 = before.1 ∧ ReferenceFrame before.2 result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query, acceptHandlerH] at supported
  exact ⟨server_side_observed setup reserve query before result supported,
    server_side_frame setup reserve query before result supported⟩


theorem current_retained_success (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK)) (token : Nat)
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before))
    (successful : result.1 = .ok (some token)) : TokenReceipt before result.2 token := by
  rw [← QueryImpl.simulateQ_compose] at supported
  exact accept_client_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
    control status authenticated before result token supported successful


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TokenReceipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TokenReceipt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenReceipt_before_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenReceipt_before_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_side_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_side_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_boundary_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_boundary_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_retained_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.current_retained_success

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceAcceptFinish
/-! The actual Server reference client derives successful token provenance from its bounded driver and replay-aware retention. Completed-outcome and bootstrap assumptions are discharged internally. -/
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

theorem accept_client_success (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK)) (token : Nat)
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
        ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run before))
    (successful : result.1 = .ok (some token)) :
    ∃ (word : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server),
      ServerReceipt before result.2 word ready ∧ token = before.2.1.1.server.sessions.length ∧
      result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨entry, first, rest⟩ := supported
  obtain ⟨word, ready, completed, observed, tokenIndex, sessions, roots, reads, _cache⟩ :=
    accept_finish_success setup checks representation seed selected pairs publicKey challenge exposed index reserve
      entry.1 entry.2 result token rest successful
  rw [accept_driver_channel] at first
  have occurred := server_admission_receipt setup checks representation seed selected pairs publicKey challenge exposed index
    9 (agreement.begin_server_agreement control status authenticated)
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial word before entry ready first completed
  have roster := server_program_sessions setup checks representation seed selected pairs publicKey challenge exposed index
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated) before entry first
  refine ⟨word, ready, ?_, tokenIndex.trans (congrArg List.length roster), ?_⟩
  · obtain ⟨receipt, handle, appended, observation, finalWord, reply, admitted, reference, installed⟩ := occurred
    refine ⟨receipt, handle, reads.trans appended, observed.trans observation, finalWord, reply, admitted, reference, ?_⟩
    rw [roots]
    exact installed
  · exact sessions.trans (congrArg (fun previous => previous ++ [some ready]) roster)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_client_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_client_success

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceServerSessions
/-! A successful token reply from the actual Current retention continuation forces a genuine Server root completion and stores precisely that reference, preserving all root receipts and cache data. -/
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

theorem accept_finish_success
    (entry : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK)) (token : Nat)
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
        ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry)).run before))
    (successful : result.1 = .ok (some token)) :
    ∃ (word : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server),
      entry = .ok (.completed word (.server ready)) ∧ result.2.1 = before.1 ∧
      token = before.2.1.1.server.sessions.length ∧
      result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      result.2.2.1.1.roots = before.2.1.1.roots ∧
      result.2.2.1.2.2 = before.2.1.2.2 ∧ result.2.2.2 = before.2.2 := by
  cases entry with
  | ok outcome =>
    cases outcome with
    | native frame =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      simp [supported] at successful
    | completed word completion =>
      cases completion with
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_spec_query, QueryImpl.compose,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
          acceptHandlerH, lift_observed_run, support_map] at supported
        obtain ⟨actual, first, rfl⟩ := supported
        have fields := retain_fields ready before.2 actual first
        have stored := retain_success ready before.2 actual token first successful
        exact ⟨word, ready, rfl, rfl, stored.1, stored.2, fields.1, fields.2.1, fields.2.2⟩
      | rejected aborted =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
        simp [supported] at successful
      | beacon ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
        simp [supported] at successful
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    simp [supported] at successful
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    simp [supported] at successful

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_finish_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_finish_success

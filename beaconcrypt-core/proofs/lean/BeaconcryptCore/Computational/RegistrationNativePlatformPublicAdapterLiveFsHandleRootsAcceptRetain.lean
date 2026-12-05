-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriver
/-! Actual Current entry and replay-aware retention preserve the private root invariant. The retained token obtains coherence from the literal bounded root completion, with no completion or successful-admission premise at the client endpoint. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual lifted Current retention channel executes the same concrete Server driver on every query. -/
theorem accept_driver_channel {I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (reserve : StateT P ProbComp Bool) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) :
    simulateQ (acceptHandlerH (n := n) (source := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed reserve index
      ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work) =
      simulateQ (serverDriverH (n := n) (source := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed index) work := by
  rw [← QueryImpl.simulateQ_compose]
  have same : ((acceptHandlerH (n := n) (source := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed reserve index
      ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift) =
      serverDriverH (n := n) (source := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed index := by
    funext query
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query, acceptHandlerH]
  rw [same]

/-- Actual Current Server entry derives state preservation and completion coherence before retention. -/
theorem accept_entry_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (reserve : StateT P ProbComp Bool) (index : Nat) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
        ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated))).run before)) :
    InvW setup.hmac result.2.2 ∧ OutcomeKnown setup.hmac result.2.2 result.1 := by
  rw [accept_driver_channel] at supported
  exact server_admission_inv setup checks representation seed selected pairs publicKey challenge exposed index 9
    (agreement.begin_server_agreement control status authenticated)
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before result prior supported

/-- The actual retention continuation consumes the coherence derived at entry and preserves the reached private state. -/
theorem accept_finish_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (reserve : StateT P ProbComp Bool) (index : Nat)
    (entry : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK))
    (prior : InvW setup.hmac before.2) (known : OutcomeKnown setup.hmac before.2 entry)
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
        ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry)).run before)) :
    InvW setup.hmac result.2.2 := by
  cases entry with
  | ok outcome =>
      cases outcome with
      | native frame =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
            simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
          exact supported.symm ▸ prior
      | completed word completion =>
          cases completion with
          | server ready =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_spec_query, QueryImpl.compose,
                RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
                acceptHandlerH, lift_observed_run, support_map] at supported
              obtain ⟨actual, first, rfl⟩ := supported
              exact retain_reference_inv setup.hmac ready before.2 actual prior known first
          | rejected aborted =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
              exact supported.symm ▸ prior
          | beacon ready =>
              simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
                simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
              exact supported.symm ▸ prior
  | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ prior
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ prior

/-- The complete actual retained client derives token coherence from its own entry, without a supplied completion or admission fact. -/
theorem accept_client_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (reserve : StateT P ProbComp Bool) (index : Nat) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Nat) × (List (Option Handle) × StateH n source P KemSK))
    (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ
      (acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index
        ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run before)) :
    InvW setup.hmac result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨entry, first, rest⟩ := supported
  have reached := accept_entry_inv setup checks representation seed selected pairs publicKey challenge exposed
    reserve index control status authenticated before entry prior first
  exact accept_finish_inv setup checks representation seed selected pairs publicKey challenge exposed
    reserve index entry.1 entry.2 result reached.1 reached.2 rest

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_driver_channel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_driver_channel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_entry_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_entry_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_finish_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_finish_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_client_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_client_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.accept_client_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_inv]

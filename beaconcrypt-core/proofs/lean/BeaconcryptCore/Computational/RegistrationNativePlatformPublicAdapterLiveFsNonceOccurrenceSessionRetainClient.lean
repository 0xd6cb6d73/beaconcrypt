-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionBoundary

/-! The original retained client executes the actual server entry, then retains the SAME Server extracted from that returned outcome. The concrete Slot handler supplies the list/provider frames and first-atom transition internally, so its full execution preserves the local session invariant without a caller freshness condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)

/-- Both literal free query lifts compose to the SAME actual observed server driver on the entire computation. -/
theorem server_entry_retain_lifts (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A) :
    simulateQ (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed
      reserveRegistration rootIndex)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work)) =
    simulateQ (Component.ServerAccept.driver (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed rootIndex) work := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query]
  rfl

/-- Executing the original entry-then-retain client internally supplies every atom-append fact on its SAME full returned state. -/
theorem server_retain_client_atom_session_invariant
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed
        reserveRegistration rootIndex)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before)) :
    AtomSessionInvariant result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, middle⟩, entered, continued⟩ := supported
  rw [server_entry_retain_lifts setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex] at entered
  have middleHeld := server_entry_atom_session_invariant setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex control status authenticated before held (outcome, middle) entered
  cases outcome with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact middleHeld
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact middleHeld
  | ok outcome =>
    cases outcome with
    | native frame =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact middleHeld
    | completed word completed =>
      cases completed with
      | rejected =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact middleHeld
      | beacon ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact middleHeld
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query] at continued
        change result ∈ support ((fun actual : RustM (Option Nat) × State n source P KemSK =>
          (actual.1, (middle.1, actual.2))) <$> (Component.ServerAccept.retain ready).run middle.2) at continued
        simp only [support_map] at continued
        obtain ⟨actual, retained, rfl⟩ := continued
        apply server_retain_atom_session_invariant ready middle.2 middleHeld _ actual retained
        intro atom
        have fresh := server_entry_atom_fresh_sessions setup checks representation seed selected pairs publicKey challenge exposed
          rootIndex control status authenticated before middle held word ready entered atom
        refine ⟨fresh.1, ?_⟩
        rw [fresh.2]
        simp
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_retain_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_retain_lifts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_client_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_client_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_retain_lifts includes [QueryImpl.simulateQ_compose]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_client_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_retain_lifts, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_fresh_sessions, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_atom_session_invariant]

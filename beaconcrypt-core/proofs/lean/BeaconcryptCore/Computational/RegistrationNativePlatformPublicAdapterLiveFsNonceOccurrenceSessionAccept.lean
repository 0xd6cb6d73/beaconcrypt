-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionRetainClient

/-! The original Current Accept controller supplies the actual entry-to-retention origin internally, through its pin, authentication, current view and reservation branches. Complete observed, public and typed Accept preserve the local session invariant on their full reached states without any caller freshness, frame or one-use promise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)

private theorem current_boundary_sessions
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary query)).run before)) :
    AtomSessionInvariant result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query] at supported
  have framed := server_side_session_provider_frame setup reserveRegistration query before result supported
  apply atom_session_frame before.2 result.2.2 held framed.1
  rw [framed.2]
  exact provider_extends_refl _

private theorem current_begin_sessions (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before)) :
    AtomSessionInvariant result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨view, middle⟩, viewed, continued⟩ := supported
  have middleHeld := current_boundary_sessions setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex .view before held (view, middle) viewed
  split at continued
  next =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact middleHeld
  next =>
    exact server_retain_client_atom_session_invariant setup checks representation seed selected pairs publicKey challenge exposed
      reserveRegistration rootIndex view.control .Fresh authenticated middle middleHeld result continued

private theorem current_after_authentication_sessions (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before)) :
    AtomSessionInvariant result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨view, middle⟩, viewed, continued⟩ := supported
  have middleHeld := current_boundary_sessions setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex .view before held (view, middle) viewed
  split at continued
  next =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact middleHeld
  next =>
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨⟨admitted, reached⟩, reserved, finished⟩ := continued
    have reachedHeld := current_boundary_sessions setup checks representation seed selected pairs publicKey challenge exposed
      reserveRegistration rootIndex .reserve middle middleHeld (admitted, reached) reserved
    split at finished
    next =>
      exact current_begin_sessions setup checks representation seed selected pairs publicKey challenge exposed
        reserveRegistration rootIndex authenticated reached reachedHeld result finished
    next =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at finished
      subst result
      exact reachedHeld

section
attribute [local irreducible] Component.ServerAccept.authentication

private theorem current_after_pin_sessions (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before)) :
    AtomSessionInvariant result.2.2 := by
  cases pin with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | ok pin =>
    cases pin with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨checked, middle⟩, authenticated, continued⟩ := supported
      have middleHeld := current_boundary_sessions setup checks representation seed selected pairs publicKey challenge exposed
        reserveRegistration rootIndex (.authenticate pin packet) before held (checked, middle) authenticated
      cases checked with
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact middleHeld
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact middleHeld
      | ok response =>
        rcases response with ⟨events, validation⟩
        cases validation
        all_goals first
          | exact current_after_authentication_sessions setup checks representation seed selected pairs publicKey challenge exposed
              reserveRegistration rootIndex _ middle middleHeld result continued
          | (simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
             subst result
             exact middleHeld)

end

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin

private theorem current_accept_sessions (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)).run before)) :
    AtomSessionInvariant result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, pinned, continued⟩ := supported
  have middleHeld := current_boundary_sessions setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex .pin before held (pin, middle) pinned
  exact current_after_pin_sessions setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex packet pin middle middleHeld result continued

end

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept

/-- Complete actual observed Accept closes its original controller and SAME-ready retention internally at arbitrary entering observations. -/
theorem server_accept_observed_atom_session_invariant (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.observed setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before) at supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, ticked, continued⟩ := supported
  have middleHeld := current_boundary_sessions setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex .tick before held (reply, middle) ticked
  exact current_accept_sessions setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex packet middle middleHeld result continued

/-- Public Accept retains the same reached invariant while erasing only its local observation carrier. -/
theorem server_accept_atom_session_invariant (packet : registration.InitPacket)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (RustM (Option Nat) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.accept setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) : AtomSessionInvariant result.2 := by
  simp only [Component.ServerAccept.accept, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact server_accept_observed_atom_session_invariant setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex packet ([], before) held actual actualSupported

/-- Actual typed Accept uses that same observed controller with all actual callbacks and full reached state. -/
theorem typed_accept_atom_session_invariant [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.accept packet)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.accept packet))).run before)) :
    AtomSessionInvariant result.2.2 :=
  server_accept_observed_atom_session_invariant cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet before held result supported
end
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_client_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_session_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_atom_session_invariant]

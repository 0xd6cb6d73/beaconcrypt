-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionFrames

/-! The real server auxiliary, journaled primitives and original observed entry retain the session list and provider lifetime. A returned atom reference therefore identifies the first provider transition and an atom-free old list from the internally maintained invariant. Retention and the full client still discharge their actual continuation obligations separately. -/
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

/-- Actual server auxiliary callbacks keep sessions and the provider with their full real role-state effects. -/
theorem server_auxiliary_session_provider_frame (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.auxiliary work).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [Component.ServerAccept.auxiliary, Component.finishNative, nativeWork,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, provider_extends_refl _⟩

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Original ordinary server primitives internally supply their session/provider frames. -/
theorem server_kernel_session_provider_frame
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.ServerAccept.kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  rcases query with (query | query) | query
  · exact server_auxiliary_session_provider_frame
      (RegistrationNativeKemBackend.serverOther setup checks representation seed query) before result supported
  · exact routed_session_provider_frame setup selected pairs publicKey challenge exposed (.inr query) before result supported
  · simp only [Component.ServerAccept.kernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, provider_extends_refl _⟩

/-- The actual journal runs before the same primitive computation and keeps its current sessions/provider. -/
theorem server_old_session_provider_frame
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run, pure_bind] at supported
  have framed := service_session_provider_frame _
    (server_kernel_session_provider_frame setup checks representation seed selected pairs publicKey challenge exposed)
    _ _ result supported
  exact framed

/-- Both original observed driver arms retain the real session list and provider lifetime, including root optional replies. -/
theorem server_driver_session_provider_frame (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      ((Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases query with
  | inl query =>
    change result ∈ support (do
      let entered ← (fun actual : Unit × State n source P KemSK => (actual.1, (before.1, actual.2))) <$>
        (Component.ServerAccept.journal (.root
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))).run before.2
      (rootProgram setup.hmac rootIndex query).run entered.2) at supported
    simp only [Component.ServerAccept.journal_run, map_pure, pure_bind,
      RegistrationWorldAgreement.recorded, List.append_nil] at supported
    have framed := root_program_session_provider_frame setup.hmac rootIndex query _ result supported
    exact framed
  | inr query =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before.2) at supported
    simp only [support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact server_old_session_provider_frame setup checks representation seed selected pairs publicKey challenge exposed
      query before.2 actual actualSupported

/-- The original literal server entry supplies the full session/provider frame internally for every Rust outcome. -/
theorem server_entry_session_provider_frame (rootIndex : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 :=
  observed_session_provider_frame _
    (server_driver_session_provider_frame setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
    _ before result supported

/-- Every actual entry outcome transports the local session invariant without any retention or success assumption. -/
theorem server_entry_atom_session_invariant (rootIndex : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before)) :
    AtomSessionInvariant result.2.2 := by
  have framed := server_entry_session_provider_frame setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex control status authenticated before result supported
  exact atom_session_frame before.2 result.2.2 held framed.1 framed.2

/-- A real atom reference supplies an atom-free SAME reached old list and the challenge phase before retention. -/
theorem server_entry_atom_fresh_sessions (rootIndex : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before after : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (word : RegistrationNativeSecretWord.Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (RustM.ok (.completed word (.server ready)), after) ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))
    (atom : ready.reference.word = .atom) :
    AtomFreeSessions after.2.1.1.server.sessions ∧ after.2.1.2.1.2 = some challenge := by
  have transition := observed_server_reference_atom_transition setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex control status authenticated before after word ready supported atom
  have framed := server_entry_session_provider_frame setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex control status authenticated before (RustM.ok (.completed word (.server ready)), after) supported
  refine ⟨?_, transition.2⟩
  rw [framed.1]
  exact held.2 transition.1
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_fresh_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_fresh_sessions

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_session_provider_frame includes [support_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_session_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_session_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_session_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_session_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_atom_fresh_sessions includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_atom_transition, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_session_provider_frame]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionServer

/-! Replay-aware retention either preserves the current session list or appends the SAME returned Server, while retaining the actual provider. Its frontend join commits the returned frontend over the actual reached Word. The local atom-append condition is later supplied by the original server entry, not by the final client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private theorem retain_session_choice {World : Type} (ready : Server)
    (before after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) (reply : Option Nat)
    (retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before = .ok (reply, after)) :
    after.sessions = before.sessions ∨ after.sessions = before.sessions ++ [some ready] := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain at retained
  split at retained
  next => cases retained
  next => cases retained
  next => cases retained; exact Or.inl rfl
  next => cases retained; exact Or.inr rfl

private theorem frontend_session_shape (ready : Server)
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (ServiceM n source P KemSK) A)
    (steps : ∀ frontend entering result, result ∈ support ((work.run frontend).run entering) →
      (result.1.2.sessions = frontend.sessions ∨ result.1.2.sessions = frontend.sessions ++ [some ready]) ∧
        result.2.1.2.1 = entering.1.2.1)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((frontendWork work).run before)) :
    (result.2.1.1.server.sessions = before.1.1.server.sessions ∨
      result.2.1.1.server.sessions = before.1.1.server.sessions ++ [some ready]) ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [frontendWork, StateT.run_bind, get_native_run, put_native_run,
    StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst result
  exact steps _ _ actual queried

/-- Actual retention supplies its same-list-or-SAME-ready append shape and exact reached provider internally. -/
theorem server_retain_session_shape (ready : Server)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.retain ready).run before)) :
    (result.2.1.1.server.sessions = before.1.1.server.sessions ∨
      result.2.1.1.server.sessions = before.1.1.server.sessions ++ [some ready]) ∧ result.2.1.2.1 = before.1.2.1 := by
  apply frontend_session_shape ready _ _ before result supported
  intro frontend entering returned returnedSupported
  simp only [StateT.run, StateT.lift, mem_support_bind_iff] at returnedSupported
  obtain ⟨actual, retained, continued⟩ := returnedSupported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst returned
  cases retention : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready frontend with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, retention,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at retained
    subst actual
    exact ⟨Or.inl rfl, rfl⟩
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, retention,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at retained
    subst actual
    exact ⟨Or.inl rfl, rfl⟩
  | ok output =>
    rcases output with ⟨reply, after⟩
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, retention,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at retained
    subst actual
    exact ⟨retain_session_choice ready frontend after reply retention, rfl⟩

/-- The real retained result transports the local session invariant using actual-entry append facts internally downstream. -/
theorem server_retain_atom_session_invariant (ready : Server)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (newAtom : ready.reference.word = RegistrationNativeSecretWord.Word.atom →
      AtomFreeSessions before.1.1.server.sessions ∧ before.1.2.1.2 ≠ none)
    (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.retain ready).run before)) :
    AtomSessionInvariant result.2 := by
  have shape := server_retain_session_shape ready before result supported
  have extended : ProviderExtends before.1.2.1 result.2.1.2.1 := by
    rw [shape.2]
    exact provider_extends_refl _
  rcases shape.1 with unchanged | appended
  · exact atom_session_frame before result.2 held unchanged extended
  · apply atom_session_append before result.2 ready held appended extended
    intro atom
    have fresh := newAtom atom
    refine ⟨fresh.1, ?_⟩
    rw [shape.2]
    exact fresh.2
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_session_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_session_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_session_shape includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_session_shape, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_append]

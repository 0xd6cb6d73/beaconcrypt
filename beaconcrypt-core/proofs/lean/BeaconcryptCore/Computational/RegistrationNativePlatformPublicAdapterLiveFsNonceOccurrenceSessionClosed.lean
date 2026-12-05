-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionSource

/-! Once an atom token has been consumed while the actual provider phase is present, the local closed condition keeps every session non-atom. Actual destructive Build and the original entry-then-retain client supply the real frames and non-atom returned reference internally; no final client premise is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I E : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)

/-- Internal post-consumption state: the provider phase is present and no live atom token remains. -/
def AtomSessionsClosed (before : State n source P KemSK) : Prop :=
  before.1.2.1.2 ≠ none ∧ AtomFreeSessions before.1.1.server.sessions

private theorem closed_phase (before after : State n source P KemSK)
    (present : before.1.2.1.2 ≠ none) (extended : ProviderExtends before.1.2.1 after.1.2.1) :
    after.1.2.1.2 ≠ none := by
  intro absent
  cases phase : before.1.2.1.2 with
  | none => exact present phase
  | some marker =>
    have persisted := extended.2 marker phase
    rw [absent] at persisted
    cases persisted

/-- The stronger internal closed condition supplies the original session invariant internally. -/
theorem closed_atom_session_invariant (before : State n source P KemSK) (held : AtomSessionsClosed before) :
    AtomSessionInvariant before := by
  constructor
  · intro left right lhs rhs leftAt rightAt leftAtom rightAtom
    exact False.elim (held.2 left lhs leftAt leftAtom)
  · intro absent
    exact False.elim (held.1 absent)

/-- Actual same-list/provider-lifetime frames retain an already consumed atom-token state. -/
theorem atom_sessions_closed_frame (before after : State n source P KemSK) (held : AtomSessionsClosed before)
    (sessions : after.1.1.server.sessions = before.1.1.server.sessions)
    (extended : ProviderExtends before.1.2.1 after.1.2.1) : AtomSessionsClosed after := by
  refine ⟨closed_phase before after held.1 extended, ?_⟩
  rw [sessions]
  exact held.2

/-- Another destructive take cannot recreate an atom token, including absent handles. -/
theorem atom_sessions_closed_take (before after : State n source P KemSK) (handle : Nat)
    (held : AtomSessionsClosed before)
    (sessions : after.1.1.server.sessions =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.1.1.server).2.sessions)
    (extended : ProviderExtends before.1.2.1 after.1.2.1) : AtomSessionsClosed after := by
  refine ⟨closed_phase before after held.1 extended, ?_⟩
  rw [sessions]
  exact (take_preserves_atom_sessions handle before.1.1.server (closed_atom_session_invariant before held).1).1 held.2

/-- The actual complete Build supplies its exact destructive take and reached provider internally. -/
theorem build_atom_sessions_closed (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (held : AtomSessionsClosed before)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    AtomSessionsClosed result.2 := by
  have provider := build_owner_provider_frame crypto decode allocation credential reservePeer helper writer handle application
    before result supported
  have extended : ProviderExtends before.1.2.1 result.2.1.2.1 := by
    rw [provider.2]
    exact provider_extends_refl _
  exact atom_sessions_closed_take before result.2 handle held
    (build_taken_sessions crypto decode allocation credential reservePeer helper writer handle application before result supported) extended

/-- Retaining the SAME non-atom returned reference cannot recreate a consumed atom token. -/
theorem server_retain_nonatom_closed (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (nonatom : ready.reference.word ≠ RegistrationNativeSecretWord.Word.atom)
    (before : State n source P KemSK) (held : AtomSessionsClosed before)
    (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.retain ready).run before)) :
    AtomSessionsClosed result.2 := by
  have shape := server_retain_session_shape ready before result supported
  refine ⟨?_, ?_⟩
  · rw [shape.2]
    exact held.1
  · rcases shape.1 with unchanged | appended
    · rw [unchanged]
      exact held.2
    · rw [appended]
      exact (append_nonatom_sessions before.1.1.server.sessions ready
        (closed_atom_session_invariant before held).1 nonatom).1 held.2

/-- Actual entry from a present provider phase returns no atom reference, so its SAME-ready retention preserves closed sessions. -/
theorem server_retain_client_atom_sessions_closed
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionsClosed before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.acceptHandler (n := n) (source := source) setup checks representation seed selected pairs publicKey challenge exposed
        reserveRegistration rootIndex)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before)) :
    AtomSessionsClosed result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, middle⟩, entered, continued⟩ := supported
  rw [server_entry_retain_lifts setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex] at entered
  have framed := server_entry_session_provider_frame setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex control status authenticated before (outcome, middle) entered
  have middleHeld := atom_sessions_closed_frame before.2 middle.2 held framed.1 framed.2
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
        have nonatom : ready.reference.word ≠ RegistrationNativeSecretWord.Word.atom := by
          cases phase : before.2.1.2.1.2 with
          | none => exact False.elim (held.1 phase)
          | some marker =>
            exact observed_server_reference_nonatom setup checks representation seed selected pairs publicKey challenge exposed
              rootIndex marker control status authenticated before middle phase word ready entered
        exact server_retain_nonatom_closed ready nonatom middle.2 middleHeld actual retained

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomSessionsClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomSessionsClosed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.closed_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.closed_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_take

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_sessions_closed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_nonatom_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_nonatom_closed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_client_atom_sessions_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_client_atom_sessions_closed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomSessionsClosed excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.closed_atom_session_invariant excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_frame excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_take excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_closed_take, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_nonatom_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_nonatom_sessions, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_session_shape]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_client_atom_sessions_closed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_retain_lifts, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_nonatom, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_nonatom_closed]

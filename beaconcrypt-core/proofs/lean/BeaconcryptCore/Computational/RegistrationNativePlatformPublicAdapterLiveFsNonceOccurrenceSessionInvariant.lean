-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceAtomSessions

/-! The internal token invariant combines at most one live atom reference with atom-free sessions while the provider phase is absent. Actual cold construction supplies it internally. Persistent provider phase, same-current list frames, destructive takes and fresh reference appends transport it; actual complete Build supplies its own take/frame facts. No final client premise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (take)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The local controller condition excludes old atom tokens before the actual first atom acquisition. -/
def AtomSessionInvariant (before : State n source P KemSK) : Prop :=
  UniqueAtomSessions before.1.1.server.sessions ∧
    (before.1.2.1.2 = none → AtomFreeSessions before.1.1.server.sessions)

private theorem phase_none_back (before after : State n source P KemSK)
    (extended : ProviderExtends before.1.2.1 after.1.2.1) (absent : after.1.2.1.2 = none) :
    before.1.2.1.2 = none := by
  cases original : before.1.2.1.2 with
  | none => rfl
  | some marker =>
    have persisted := extended.2 marker original
    rw [absent] at persisted
    cases persisted

/-- Literal cold construction supplies empty sessions and the absent phase for every actual native input. -/
theorem atom_session_cold (nativeBefore : RegistrationNativeKemServerState.State n source × P) :
    AtomSessionInvariant (cold (KemSK := KemSK) nativeBefore) := by
  constructor
  · exact atom_sessions_empty.2
  · intro _
    exact atom_sessions_empty.1

/-- Actual unchanged session lists and persistent provider phase transport the local invariant. -/
theorem atom_session_frame (before after : State n source P KemSK) (held : AtomSessionInvariant before)
    (sessions : after.1.1.server.sessions = before.1.1.server.sessions)
    (extended : ProviderExtends before.1.2.1 after.1.2.1) : AtomSessionInvariant after := by
  constructor
  · rw [sessions]
    exact held.1
  · intro absent
    rw [sessions]
    exact held.2 (phase_none_back before after extended absent)

/-- Actual destructive take preserves the internal condition with the SAME reached provider phase. -/
theorem atom_session_take (before after : State n source P KemSK) (handle : Nat)
    (held : AtomSessionInvariant before)
    (sessions : after.1.1.server.sessions = (take handle before.1.1.server).2.sessions)
    (extended : ProviderExtends before.1.2.1 after.1.2.1) : AtomSessionInvariant after := by
  have taken := take_preserves_atom_sessions handle before.1.1.server held.1
  constructor
  · rw [sessions]
    exact taken.2
  · intro absent
    rw [sessions]
    exact taken.1 (held.2 (phase_none_back before after extended absent))

/-- Atom appends require internally established old-list absence and reached nonempty phase; non-atom appends need neither. -/
theorem atom_session_append (before after : State n source P KemSK) (ready : Server)
    (held : AtomSessionInvariant before)
    (sessions : after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready])
    (extended : ProviderExtends before.1.2.1 after.1.2.1)
    (newAtom : ready.reference.word = RegistrationNativeSecretWord.Word.atom →
      AtomFreeSessions before.1.1.server.sessions ∧ after.1.2.1.2 ≠ none) : AtomSessionInvariant after := by
  by_cases atom : ready.reference.word = RegistrationNativeSecretWord.Word.atom
  · have fresh := newAtom atom
    constructor
    · rw [sessions]
      exact append_atom_unique before.1.1.server.sessions ready fresh.1
    · intro absent
      exact False.elim (fresh.2 absent)
  · have appended := append_nonatom_sessions before.1.1.server.sessions ready held.1 atom
    constructor
    · rw [sessions]
      exact appended.2
    · intro absent
      rw [sessions]
      exact appended.1 (held.2 (phase_none_back before after extended absent))

/-- Complete actual Build internally supplies both its exact taken list and its real provider frame. -/
theorem build_atom_session_invariant (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (held : AtomSessionInvariant before)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    AtomSessionInvariant result.2 := by
  have provider := build_owner_provider_frame crypto decode allocation credential reservePeer helper writer handle application
    before result supported
  have extended : ProviderExtends before.1.2.1 result.2.1.2.1 := by
    rw [provider.2]
    exact provider_extends_refl _
  exact atom_session_take before result.2 handle held
    (build_taken_sessions crypto decode allocation credential reservePeer helper writer handle application before result supported)
    extended

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomSessionInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomSessionInvariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_take

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomSessionInvariant excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_cold includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_empty]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_frame excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_take includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_preserves_atom_sessions]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_append includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_atom_unique,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_nonatom_sessions]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_session_invariant includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_take]

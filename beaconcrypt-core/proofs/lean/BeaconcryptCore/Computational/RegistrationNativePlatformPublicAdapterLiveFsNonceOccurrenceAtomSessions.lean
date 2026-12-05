-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceReferenceEntry

/-! Actual token storage preserves the absence or uniqueness of atom-tagged references. Taking the unique atom token removes every live atom reference, and the actual complete Build retains exactly that taken list through all failures and callbacks. These local token conditions remain internal controller obligations, not final client premises. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (take retain)

/-- No live stored token has an atom-tagged reference. -/
def AtomFreeSessions (slots : List (Option Server)) : Prop :=
  ∀ (index : Nat) (ready : Server), slots[index]? = some (some ready) → ready.reference.word ≠ Word.atom

/-- At most one live token index has an atom-tagged reference; no equality of byte-derived keys is assumed. -/
def UniqueAtomSessions (slots : List (Option Server)) : Prop :=
  ∀ (left right : Nat) (lhs rhs : Server), slots[left]? = some (some lhs) → slots[right]? = some (some rhs) →
    lhs.reference.word = Word.atom → rhs.reference.word = Word.atom → left = right

private theorem set_none_origin (slots : List (Option Server)) (handle index : Nat) (ready : Server)
    (found : (slots.set handle none)[index]? = some (some ready)) :
    slots[index]? = some (some ready) ∧ index ≠ handle := by
  by_cases same : index = handle
  · subst index
    by_cases bound : handle < slots.length <;> simp [bound] at found
  · exact ⟨by simpa [List.getElem?_set, Ne.symm same] using found, same⟩

private theorem append_origin (slots : List (Option Server)) (added : Server) (index : Nat) (ready : Server)
    (found : (slots ++ [some added])[index]? = some (some ready)) :
    slots[index]? = some (some ready) ∨ (index = slots.length ∧ ready = added) := by
  by_cases bound : index < slots.length
  · exact Or.inl (by simpa only [List.getElem?_append_left bound] using found)
  · have after : slots.length ≤ index := Nat.le_of_not_gt bound
    rw [List.getElem?_append_right after] at found
    cases offset : index - slots.length with
    | zero =>
      have atEnd : index = slots.length := by omega
      simp only [offset, List.getElem?_cons_zero, Option.some.injEq] at found
      exact Or.inr ⟨atEnd, found.symm⟩
    | succ rest => simp [offset] at found

/-- The literal initial empty list supplies both local token conditions internally. -/
theorem atom_sessions_empty : AtomFreeSessions [] ∧ UniqueAtomSessions [] := by
  constructor
  · intro index ready found
    simp at found
  · intro left right lhs rhs found
    simp at found

/-- Actual destructive take retains both the atom-free and single-atom properties. -/
theorem take_preserves_atom_sessions {World : Type} (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (unique : UniqueAtomSessions before.sessions) :
    (AtomFreeSessions before.sessions → AtomFreeSessions (take handle before).2.sessions) ∧
      UniqueAtomSessions (take handle before).2.sessions := by
  cases found : before.sessions[handle]? with
  | none => simpa only [take, found] using And.intro (fun (free : AtomFreeSessions before.sessions) => free) unique
  | some slot =>
    cases slot with
    | none => simpa only [take, found] using And.intro (fun (free : AtomFreeSessions before.sessions) => free) unique
    | some selected =>
      simp only [take, found]
      constructor
      · intro free index ready reached
        exact free index ready (set_none_origin before.sessions handle index ready reached).1
      · intro left right lhs rhs leftAt rightAt leftAtom rightAtom
        exact unique left right lhs rhs
          (set_none_origin before.sessions handle left lhs leftAt).1
          (set_none_origin before.sessions handle right rhs rightAt).1 leftAtom rightAtom

/-- Taking the unique actual atom token leaves no live atom reference, including every later callback failure. -/
theorem take_atom_clears_atom_sessions {World : Type} (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) (selected : Server)
    (found : before.sessions[handle]? = some (some selected))
    (atom : selected.reference.word = Word.atom) (unique : UniqueAtomSessions before.sessions) :
    AtomFreeSessions (take handle before).2.sessions := by
  simp only [take, found]
  intro index ready reached isAtom
  obtain ⟨old, different⟩ := set_none_origin before.sessions handle index ready reached
  exact different (unique index handle ready selected old found isAtom atom)

/-- Appending a non-atom token preserves both local token properties at every old and new index. -/
theorem append_nonatom_sessions (slots : List (Option Server)) (added : Server)
    (unique : UniqueAtomSessions slots) (nonatom : added.reference.word ≠ Word.atom) :
    (AtomFreeSessions slots → AtomFreeSessions (slots ++ [some added])) ∧
      UniqueAtomSessions (slots ++ [some added]) := by
  constructor
  · intro free index ready found
    rcases append_origin slots added index ready found with old | ⟨_, rfl⟩
    · exact free index ready old
    · exact nonatom
  · intro left right lhs rhs leftAt rightAt leftAtom rightAtom
    rcases append_origin slots added left lhs leftAt with oldLeft | ⟨_, rfl⟩
    · rcases append_origin slots added right rhs rightAt with oldRight | ⟨_, rfl⟩
      · exact unique left right lhs rhs oldLeft oldRight leftAtom rightAtom
      · exact False.elim (nonatom rightAtom)
    · exact False.elim (nonatom leftAtom)

/-- A newly appended atom can be the sole live atom only when all old tokens are non-atom. -/
theorem append_atom_unique (slots : List (Option Server)) (added : Server)
    (free : AtomFreeSessions slots) : UniqueAtomSessions (slots ++ [some added]) := by
  intro left right lhs rhs leftAt rightAt leftAtom rightAtom
  rcases append_origin slots added left lhs leftAt with oldLeft | ⟨leftEnd, _⟩
  · exact False.elim (free left lhs oldLeft leftAtom)
  · rcases append_origin slots added right rhs rightAt with oldRight | ⟨rightEnd, _⟩
    · exact False.elim (free right rhs oldRight rightAtom)
    · exact leftEnd.trans rightEnd.symm

/-- Actual retention of a non-atom reference preserves both properties through refused and appended outcomes. -/
theorem retain_nonatom_sessions {World : Type} (ready : Server)
    (before after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) (reply : Option Nat)
    (unique : UniqueAtomSessions before.sessions) (nonatom : ready.reference.word ≠ Word.atom)
    (retained : retain ready before = .ok (reply, after)) :
    (AtomFreeSessions before.sessions → AtomFreeSessions after.sessions) ∧ UniqueAtomSessions after.sessions := by
  unfold retain at retained
  split at retained
  next => cases retained
  next => cases retained
  next => cases retained; exact ⟨fun free => free, unique⟩
  next => cases retained; exact append_nonatom_sessions before.sessions ready unique nonatom

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Actual complete Build keeps the taken list, so consuming its unique atom token cannot resurrect one. -/
theorem build_atom_clears_atom_sessions (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (selected : Server)
    (found : before.1.1.server.sessions[handle]? = some (some selected))
    (atom : selected.reference.word = Word.atom) (unique : UniqueAtomSessions before.1.1.server.sessions)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (supported : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    AtomFreeSessions result.2.1.1.server.sessions := by
  rw [build_taken_sessions crypto decode allocation credential reservePeer helper writer handle application before result supported]
  exact take_atom_clears_atom_sessions handle before.1.1.server selected found atom unique

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomFreeSessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomFreeSessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.UniqueAtomSessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.UniqueAtomSessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_preserves_atom_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_preserves_atom_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_atom_clears_atom_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_atom_clears_atom_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_nonatom_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_nonatom_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_atom_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_atom_unique

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_nonatom_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_nonatom_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_clears_atom_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_clears_atom_sessions

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomFreeSessions excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.UniqueAtomSessions excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_sessions_empty excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_preserves_atom_sessions excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_atom_clears_atom_sessions excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_nonatom_sessions excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_atom_unique excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_nonatom_sessions excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_atom_clears_atom_sessions includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.build_taken_sessions,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_atom_clears_atom_sessions]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceAtomRoots

/-! The actual root memoizer creates a selected entry only at its selected ordinal, retains every existing entry, and later returns that same selected handle only at the same message. Repeated memo hits are preserved rather than treated as new roots. The invariant below is a local induction obligation, not a client hypothesis. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (RootCacheH)
open PqxdhCorrelatedExtractFamily (Message)

/-- The complete supported result is either an unchanged hit or one actual miss/cache insertion. -/
theorem root_memo_shape (index : Nat) (message : Message) (before : RootCacheH)
    (result : CellService.Handle × RootCacheH)
    (supported : result ∈ support ((root index message).run before)) :
    (∃ handle, before.1 message = some handle ∧ result = (handle, before)) ∨
      (before.1 message = none ∧
        result.2 = (before.1.cacheQuery message result.1, before.2 + 1) ∧
        (result.1 = .root ↔ before.2 = index)) := by
  cases found : before.1 message with
  | some handle =>
    left
    simp only [root, StateT.run, found, support_pure, Set.mem_singleton_iff] at supported
    exact ⟨handle, rfl, supported⟩
  | none =>
    right
    by_cases selected : before.2 = index
    · simp only [root, StateT.run, found, selected, ite_true, support_pure,
        Set.mem_singleton_iff] at supported
      subst result
      refine ⟨rfl, ?_, ?_⟩
      · simp only [selected]
      · exact ⟨fun _ => selected, fun _ => rfl⟩
    · simp only [root, StateT.run, found, selected, ite_false, mem_support_bind_iff] at supported
      obtain ⟨sampled, _, final⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at final
      subst result
      refine ⟨rfl, rfl, ?_⟩
      constructor
      · intro impossible
        cases impossible
      · intro impossible
        exact False.elim (selected impossible)

/-- Every already cached reply survives every actual root query, with its complete reached state. -/
theorem root_memo_retains (index : Nat) (query message : Message) (handle : CellService.Handle)
    (before : RootCacheH) (cached : before.1 message = some handle)
    (result : CellService.Handle × RootCacheH)
    (supported : result ∈ support ((root index query).run before)) :
    result.2.1 message = some handle := by
  rcases root_memo_shape index query before result supported with ⟨_, _, rfl⟩ | ⟨missing, reached, _⟩
  · exact cached
  · rw [reached]
    by_cases same : message = query
    · subst message
      cases cached.symm.trans missing
    · rw [QueryCache.cacheQuery_of_ne _ _ same]
      exact cached

/-- Actual root queries never decrease the memo ordinal. -/
theorem root_memo_ordinal (index : Nat) (message : Message) (before : RootCacheH)
    (result : CellService.Handle × RootCacheH)
    (supported : result ∈ support ((root index message).run before)) :
    before.2 ≤ result.2.2 := by
  rcases root_memo_shape index message before result supported with ⟨_, _, rfl⟩ | ⟨_, reached, _⟩
  · exact Nat.le_refl _
  · rw [reached]
    exact Nat.le_succ _

/-- Before the selected ordinal there is no selected entry; afterwards exactly one message owns it. -/
def RootMemoInvariant (index : Nat) (memo : RootCacheH) : Prop :=
  (memo.2 ≤ index ∧ ∀ message, memo.1 message ≠ some CellService.Handle.root) ∨
    (index < memo.2 ∧ ∃ selected, memo.1 selected = some CellService.Handle.root ∧
      ∀ message, memo.1 message = some CellService.Handle.root → message = selected)

/-- The literal empty memo and zero ordinal satisfy the invariant for every selected index. -/
theorem root_memo_initial (index : Nat) : RootMemoInvariant index (default, 0) := by
  left
  refine ⟨Nat.zero_le _, ?_⟩
  intro message impossible
  change (none : Option CellService.Handle) = some CellService.Handle.root at impossible
  cases impossible

/-- The actual root callback internally preserves its single-selected-message invariant. -/
theorem root_memo_invariant (index : Nat) (message : Message) (before : RootCacheH)
    (held : RootMemoInvariant index before) (result : CellService.Handle × RootCacheH)
    (supported : result ∈ support ((root index message).run before)) :
    RootMemoInvariant index result.2 := by
  classical
  rcases root_memo_shape index message before result supported with ⟨_, _, rfl⟩ | ⟨missing, reached, rootIff⟩
  · exact held
  · rw [reached]
    rcases held with ⟨notYet, absent⟩ | ⟨passed, selected, present, unique⟩
    · by_cases atIndex : before.2 = index
      · right
        refine ⟨by omega, message, ?_, ?_⟩
        · rw [(rootIff.mpr atIndex), QueryCache.cacheQuery_self]
        · intro queried rooted
          by_contra different
          rw [QueryCache.cacheQuery_of_ne _ _ different] at rooted
          exact absent queried rooted
      · left
        refine ⟨by omega, ?_⟩
        intro queried rooted
        by_cases same : queried = message
        · subst queried
          rw [QueryCache.cacheQuery_self] at rooted
          have selected := Option.some.inj rooted
          exact atIndex (rootIff.mp selected)
        · rw [QueryCache.cacheQuery_of_ne _ _ same] at rooted
          exact absent queried rooted
    · right
      refine ⟨by omega, selected, ?_, ?_⟩
      · by_cases same : selected = message
        · subst selected
          cases present.symm.trans missing
        · rw [QueryCache.cacheQuery_of_ne _ _ same]
          exact present
      · intro queried rooted
        by_cases same : queried = message
        · subst queried
          rw [QueryCache.cacheQuery_self] at rooted
          have selectedReply := Option.some.inj rooted
          have atIndex := rootIff.mp selectedReply
          omega
        · rw [QueryCache.cacheQuery_of_ne _ _ same] at rooted
          exact unique queried rooted

/-- Once a selected message is present, every later selected reply is a hit at that SAME message. -/
theorem root_memo_selected_same (index : Nat) (selected query : Message) (before : RootCacheH)
    (held : RootMemoInvariant index before) (present : before.1 selected = some CellService.Handle.root)
    (result : CellService.Handle × RootCacheH)
    (supported : result ∈ support ((root index query).run before)) (rooted : result.1 = .root) :
    query = selected ∧ result.2 = before := by
  rcases held with ⟨_, absent⟩ | ⟨passed, chosen, cached, unique⟩
  · exact False.elim (absent selected present)
  · have chosenEq : selected = chosen := unique selected present
    rcases root_memo_shape index query before result supported with ⟨handle, found, returned⟩ | ⟨_, _, rootIff⟩
    · subst result
      refine ⟨?_, rfl⟩
      change handle = CellService.Handle.root at rooted
      rw [rooted] at found
      exact (unique query found).trans chosenEq.symm
    · have atIndex := rootIff.mp rooted
      omega
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootMemoInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootMemoInvariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_selected_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_selected_same

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_shape includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_retains includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_shape]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_ordinal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_shape]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootMemoInvariant excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_initial excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_shape]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_selected_same includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_shape]

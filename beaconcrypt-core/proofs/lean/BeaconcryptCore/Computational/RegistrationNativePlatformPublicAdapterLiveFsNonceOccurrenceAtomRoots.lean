-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceNonceSampling

/-! An actual selected root response comes only from an admitted atom word and its same memo execution. Literal words return known handles. These local origin and native-map facts preserve memo hits and introduce no assumption that a root is fresh on each call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The selected symbolic handle occurs only under an atom descriptor in the actual native map. -/
def AtomRootTable (roots : Key → CellService.Handle) : Prop :=
  ∀ descriptor, roots descriptor = .root → descriptor.word = .atom

/-- A concrete map update preserves that local invariant when its actual selected reply has an atom descriptor. -/
theorem atom_root_table_update (roots : Key → CellService.Handle) (descriptor : Key) (handle : CellService.Handle)
    (held : AtomRootTable roots) (selected : handle = .root → descriptor.word = .atom) :
    AtomRootTable (Function.update roots descriptor handle) := by
  classical
  intro queried rooted
  by_cases same : queried = descriptor
  · subst queried
    simp only [Function.update] at rooted
    exact selected rooted
  · simp only [Function.update, same] at rooted
    exact held queried rooted

/-- The full actual root leaf installs only its own returned optional handle, at its actual request/word key. -/
theorem root_leaf_native_roots (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    result.2.1.1.roots = (match result.1 with
      | none => before.1.1.roots
      | some handle => Function.update before.1.1.roots
          (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle) := by
  simp only [rootLeaf, StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [ite_eq_left admitted] at supported
    cases word with
    | literal value =>
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
    | atom =>
      rw [mem_support_bind_iff] at supported
      obtain ⟨actual, _, final⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at final
      subst result
      cases actual.1 <;> rfl
  · rw [ite_eq_right admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl

/-- Literal shared-secret words never return the selected symbolic root handle, even when their bytes alias. -/
theorem root_leaf_literal_not_selected (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (value : PqxdhKemIndCca.MlKemSharedSecret)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request (.literal value)).run before)) :
    result.1 ≠ some .root := by
  classical
  simp only [rootLeaf, StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [ite_eq_left admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    intro impossible
    cases impossible
  · rw [ite_eq_right admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    intro impossible
    cases impossible

/-- A selected reply internally identifies the actual admitted atom branch and SAME reached memo result. -/
theorem root_leaf_selected_origin (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before))
    (selected : result.1 = some .root) :
    word = .atom ∧ RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request ∧
      (CellService.Handle.root, result.2.2) ∈ support ((root index
        (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request)).run before.2) := by
  classical
  cases word with
  | literal value => exact False.elim (root_leaf_literal_not_selected hmac index request value before result supported selected)
  | atom =>
    simp only [rootLeaf, StateT.run] at supported
    by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
    · rw [ite_eq_left admitted, mem_support_bind_iff] at supported
      obtain ⟨actual, queried, final⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at final
      subst result
      rw [support_map] at queried
      obtain ⟨memo, memoSupported, rfl⟩ := queried
      have handle : memo.1 = CellService.Handle.root := Option.some.inj selected
      refine ⟨rfl, admitted, ?_⟩
      have memoEq : memo = (CellService.Handle.root, memo.2) := Prod.ext handle rfl
      change (CellService.Handle.root, memo.2) ∈ support
        (root index (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request) before.2)
      rw [← memoEq]
      exact memoSupported
    · rw [ite_eq_right admitted] at supported
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      cases selected

/-- The actual root callback supplies its atom-only map update condition from its own returned result. -/
theorem root_leaf_atom_table (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word)
    (before : State n source P KemSK) (held : AtomRootTable before.1.1.roots)
    (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    AtomRootTable result.2.1.1.roots := by
  rw [root_leaf_native_roots hmac index request word before result supported]
  cases reply : result.1 with
  | none => exact held
  | some handle =>
    apply atom_root_table_update _ _ _ held
    intro rooted
    have selected : result.1 = some CellService.Handle.root := reply.trans (congrArg some rooted)
    exact (root_leaf_selected_origin hmac index request word before result supported selected).1
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomRootTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomRootTable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_root_table_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_root_table_update

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_native_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_native_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_literal_not_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_literal_not_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_atom_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_atom_table

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.AtomRootTable excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_root_table_update excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_native_roots includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_literal_not_selected includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_origin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_literal_not_selected]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_atom_table includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_native_roots, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_origin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_root_table_update]

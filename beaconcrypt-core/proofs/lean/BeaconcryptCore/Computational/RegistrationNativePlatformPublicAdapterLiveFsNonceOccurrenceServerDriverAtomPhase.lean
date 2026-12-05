-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceServerAtomPhase

/-! The actual literal server entry records the challenge phase whenever its outcome carries an atom. Driver recursion retains the original binding and complete reached state; root completion preserves the word and the actual phase effects. This supplies a local two-entry exclusion without a final caller freshness or source promise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame step)
open RegistrationAgreementExecutor (Retains)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCellService

private theorem atom_phase_old_driver_run {S J Value : Type} {target : OracleSpec J}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT S (OracleComp target)))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value) (before : S) :
    (simulateQ implementation (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift work)).run before =
      (simulateQ (fun query => implementation (.inr query)) work).run before := by
  rw [← QueryImpl.simulateQ_compose]
  have same : implementation ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift =
      (fun query => implementation (.inr query)) := by
    funext query
    exact simulateQ_spec_query implementation (.inr query)
  rw [same]

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The full actual server driver preserves atom-to-challenge phase association on every successful outcome. -/
theorem observed_server_driver_atom_phase (rootIndex : Nat) (fuel : Nat)
    (binding : session.RegistrationBinding) (frame : Frame) (held : Retains (.server binding) frame.skeleton)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (prior : frame.word = .atom → before.2.1.2.1.2 = some challenge)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before))
    (successful : result.1 = .ok outcome) : rootOutcomeWord outcome = .atom → result.2.2.1.2.1.2 = some challenge := by
  induction fuel generalizing frame before result outcome with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
    exact prior
  | succ fuel ih =>
    cases skeleton : frame.skeleton
    case RootKdf original =>
      have lifetime := observed_owner_provider_program
        (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
        (server_driver_owner_provider_lifetime setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive (fuel + 1) frame)
        before result supported
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, _, returned⟩ := supported
      subst result
      cases successful
      exact fun atom => lifetime.2.2 challenge (prior atom)
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        simulateQ_bind, StateT.run_bind, atom_phase_old_driver_run, mem_support_bind_iff] at supported
      obtain ⟨⟨actual, reached⟩, actualSupported, continued⟩ := supported
      cases actual with
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        cases successful
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
        subst result
        cases successful
      | ok next =>
        have kept := observed_server_step_atom_phase setup checks representation seed selected pairs publicKey challenge exposed
          rootIndex binding frame next held before prior (.ok next, reached) actualSupported rfl
        have nextHeld := interpreted_word_step_binding _ (.server binding) frame next held before
          (.ok next, reached) actualSupported rfl
        exact ih next nextHeld reached kept result outcome continued successful

/-- The literal original server entry supplies its own initial role and non-atom word before the actual driver. -/
theorem observed_server_entry_atom_phase (rootIndex : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))
    (successful : result.1 = .ok outcome) : rootOutcomeWord outcome = .atom → result.2.2.1.2.1.2 = some challenge := by
  cases entered : agreement.begin_server_agreement control status authenticated with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
  | ok phase =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered] at supported
    exact observed_server_driver_atom_phase setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex 9 authenticated.binding ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩
      (server_entry_binding control status authenticated phase entered) before (by intro impossible; cases impossible)
      result outcome supported successful

/-- Atom acquisition by the original entry crosses exactly from an absent phase to the same challenge phase. -/
theorem observed_server_entry_atom_transition (rootIndex : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))
    (successful : result.1 = .ok outcome) (atom : rootOutcomeWord outcome = .atom) :
    before.2.1.2.1.2 = none ∧ result.2.2.1.2.1.2 = some challenge := by
  exact ⟨observed_server_entry_atom_phase_none setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex control status authenticated before result outcome supported successful atom,
    observed_server_entry_atom_phase setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex control status authenticated before result outcome supported successful atom⟩

/-- Consecutive actual server entries from the SAME reached full state cannot both return atom-bearing outcomes. -/
theorem observed_server_consecutive_entries_no_second_atom (firstIndex secondIndex : Nat)
    (firstControl secondControl : pqxdh.ServerState) (firstStatus secondStatus : pqxdh.RegistrationStatus)
    (firstAuthenticated secondAuthenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (firstResult secondResult : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (firstOutcome secondOutcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (firstSupported : firstResult ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed firstIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
        firstControl firstStatus firstAuthenticated)).run before))
    (firstSuccessful : firstResult.1 = .ok firstOutcome) (firstAtom : rootOutcomeWord firstOutcome = .atom)
    (secondSupported : secondResult ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed secondIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
        secondControl secondStatus secondAuthenticated)).run firstResult.2))
    (secondSuccessful : secondResult.1 = .ok secondOutcome) : rootOutcomeWord secondOutcome ≠ .atom := by
  have phase := observed_server_entry_atom_phase setup checks representation seed selected pairs publicKey challenge exposed
    firstIndex firstControl firstStatus firstAuthenticated before firstResult firstOutcome firstSupported firstSuccessful firstAtom
  exact observed_server_entry_no_atom setup checks representation seed selected pairs publicKey challenge exposed
    secondIndex challenge secondControl secondStatus secondAuthenticated firstResult.2 phase
    secondResult secondOutcome secondSupported secondSuccessful
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence



/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_atom_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_atom_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_transition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_consecutive_entries_no_second_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_consecutive_entries_no_second_atom

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_atom_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_step_binding, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_owner_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_binding]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_transition includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase_none]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_consecutive_entries_no_second_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom]

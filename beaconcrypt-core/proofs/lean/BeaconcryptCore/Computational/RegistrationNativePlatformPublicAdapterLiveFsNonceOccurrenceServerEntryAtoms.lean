-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceServerAtoms

/-! The actual server driver cannot acquire a new atom after the provider phase is present. Every entered old step retains the same phase and server binding; a root branch returns the word it already had. The literal server entry supplies its initial word and role internally, keeping the complete reached observation and Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame Spec step)
open RegistrationAgreementExecutor (Retains)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- The actual driver outcome carries the original word on both native and completed branches. -/
def rootOutcomeWord : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome → Word
  | .native frame => frame.word
  | .completed word _ => word

private theorem old_driver_run {S J Value : Type} {target : OracleSpec J}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT S (OracleComp target))) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value) (before : S) :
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

/-- Every successful actual server driver result keeps a non-atom entering word once the phase is present. -/
theorem observed_server_driver_no_atom (rootIndex : Nat) (marker : MlKem768Ciphertext)
    (fuel : Nat) (binding : session.RegistrationBinding) (frame : Frame)
    (held : Retains (.server binding) frame.skeleton) (literal : frame.word ≠ .atom)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (present : before.2.1.2.1.2 = some marker)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before))
    (successful : result.1 = .ok outcome) : rootOutcomeWord outcome ≠ .atom := by
  induction fuel generalizing frame before result outcome with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases successful
    exact literal
  | succ fuel ih =>
    cases skeleton : frame.skeleton
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, _, returned⟩ := supported
      subst result
      cases successful
      exact literal
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        simulateQ_bind, StateT.run_bind, old_driver_run, mem_support_bind_iff] at supported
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
        have kept := observed_server_step_phase_literal setup checks representation seed selected pairs publicKey challenge exposed
          rootIndex marker before present binding frame next held literal (.ok next, reached) actualSupported rfl
        exact ih next kept.2.2 kept.1 reached kept.2.1 result outcome continued successful

/-- The literal original server entry supplies both its role and its initial non-atom word. -/
theorem observed_server_entry_no_atom (rootIndex : Nat) (marker : MlKem768Ciphertext)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (present : before.2.1.2.1.2 = some marker)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))
    (successful : result.1 = .ok outcome) : rootOutcomeWord outcome ≠ .atom := by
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
    exact observed_server_driver_no_atom setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex marker 9 authenticated.binding
      ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩
      (server_entry_binding control status authenticated phase entered) (by intro impossible; cases impossible)
      before present result outcome supported successful

/-- The same entire successful entry result retains the already present provider phase. -/
theorem observed_server_entry_phase_literal (rootIndex : Nat) (marker : MlKem768Ciphertext)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (present : before.2.1.2.1.2 = some marker)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))
    (successful : result.1 = .ok outcome) :
    rootOutcomeWord outcome ≠ .atom ∧ result.2.2.1.2.1.2 = some marker := by
  refine ⟨observed_server_entry_no_atom setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex marker control status authenticated before present result outcome supported successful, ?_⟩
  have lifetime := observed_owner_provider_program
    (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
    (server_driver_owner_provider_lifetime setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)
    before result supported
  exact lifetime.2.2 marker present

/-- Any actual atom-bearing server entry must have entered before the provider phase became present. -/
theorem observed_server_entry_atom_phase_none (rootIndex : Nat)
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
    before.2.1.2.1.2 = none := by
  cases present : before.2.1.2.1.2 with
  | none => rfl
  | some marker =>
    exact False.elim ((observed_server_entry_no_atom setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex marker control status authenticated before present result outcome supported successful) atom)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence



/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.rootOutcomeWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.rootOutcomeWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_no_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_phase_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_phase_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase_none

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.rootOutcomeWord excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_step_phase_literal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_driver_no_atom, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_binding]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_phase_literal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_owner_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_phase_none includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom]

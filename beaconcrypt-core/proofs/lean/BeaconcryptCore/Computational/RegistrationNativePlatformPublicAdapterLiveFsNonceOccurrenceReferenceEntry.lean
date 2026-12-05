-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootReferences

/-! Literal Server and Beacon entries internally supply the same completed reference-word association. For actual Server execution an atom-tagged returned reference implies the original provider phase transition, while an already-present phase forbids such a reference. Full observations/backend and original Rust branches are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Outcome)

/-- The literal server entry supplies the completed reference-word property through its actual nine-step driver. -/
theorem root_server_entry_reference_word (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (outcome : Outcome)
    (supported : RustM.ok outcome ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)) :
    OutcomeReferenceWord outcome := by
  cases entered : agreement.begin_server_agreement control status authenticated with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | ok phase =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered] at supported
    exact root_driver_reference_word 9
      ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ outcome supported

/-- The literal Beacon entry supplies the same actual property without identifying the two role records. -/
theorem root_beacon_entry_reference_word (authenticated : registration.AuthenticatedResponse) (outcome : Outcome)
    (supported : RustM.ok outcome ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)) :
    OutcomeReferenceWord outcome := by
  cases entered : agreement.begin_beacon_agreement authenticated with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | ok phase =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered] at supported
    exact root_driver_reference_word 9
      ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ outcome supported

/-- Arbitrary actual stateful interpretation retains the SAME server outcome and all extra state. -/
theorem interpreted_server_entry_reference_word {I S : Type} {spec : OracleSpec I}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT S (OracleComp spec)))
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (before : S) (result : RustM Outcome × S) (outcome : Outcome)
    (supported : result ∈ support ((simulateQ implementation
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))
    (successful : result.1 = .ok outcome) : OutcomeReferenceWord outcome := by
  have original := interpreted_full_result_support implementation _ before result supported
  rw [successful] at original
  exact root_server_entry_reference_word control status authenticated outcome original

/-- Arbitrary actual stateful interpretation retains the distinct SAME Beacon outcome and its extra state. -/
theorem interpreted_beacon_entry_reference_word {I S : Type} {spec : OracleSpec I}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT S (OracleComp spec)))
    (authenticated : registration.AuthenticatedResponse) (before : S) (result : RustM Outcome × S) (outcome : Outcome)
    (supported : result ∈ support ((simulateQ implementation
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run before))
    (successful : result.1 = .ok outcome) : OutcomeReferenceWord outcome := by
  have original := interpreted_full_result_support implementation _ before result supported
  rw [successful] at original
  exact root_beacon_entry_reference_word authenticated outcome original

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- An already-present actual provider phase forbids an atom-tagged returned Server reference. -/
theorem observed_server_reference_nonatom (rootIndex : Nat) (marker : MlKem768Ciphertext)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before after : List (Option CellService.Handle) × State n source P KemSK)
    (present : before.2.1.2.1.2 = some marker) (word : Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (RustM.ok (.completed word (.server ready)), after) ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before)) :
    ready.reference.word ≠ .atom := by
  have associated := interpreted_server_entry_reference_word
    (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
    control status authenticated before (.ok (.completed word (.server ready)), after) _ supported rfl
  change ready.reference.word = word at associated
  rw [associated]
  exact observed_server_entry_no_atom setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex marker control status authenticated before present (RustM.ok (.completed word (.server ready)), after)
    (.completed word (.server ready)) supported rfl

/-- An actual returned atom reference internally identifies the SAME absent-to-challenge provider transition. -/
theorem observed_server_reference_atom_transition (rootIndex : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before after : List (Option CellService.Handle) × State n source P KemSK) (word : Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (RustM.ok (.completed word (.server ready)), after) ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))
    (atom : ready.reference.word = .atom) :
    before.2.1.2.1.2 = none ∧ after.2.1.2.1.2 = some challenge := by
  have associated := interpreted_server_entry_reference_word
    (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
    control status authenticated before (.ok (.completed word (.server ready)), after) _ supported rfl
  change ready.reference.word = word at associated
  exact observed_server_entry_atom_transition setup checks representation seed selected pairs publicKey challenge exposed
    rootIndex control status authenticated before (.ok (.completed word (.server ready)), after)
    (.completed word (.server ready)) supported rfl (associated.symm.trans atom)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_server_entry_reference_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_server_entry_reference_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_reference_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_reference_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_server_entry_reference_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_server_entry_reference_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_beacon_entry_reference_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_beacon_entry_reference_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_nonatom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_nonatom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_atom_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_atom_transition

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_server_entry_reference_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_reference_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_server_entry_reference_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_server_entry_reference_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_beacon_entry_reference_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_reference_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_nonatom includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_server_entry_reference_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_no_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_reference_atom_transition includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_server_entry_reference_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_server_entry_atom_transition]

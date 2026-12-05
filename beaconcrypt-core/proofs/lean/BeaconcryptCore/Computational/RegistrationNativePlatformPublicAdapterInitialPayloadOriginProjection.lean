-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation
/-! Recipient-designation projection preserves the first original bundle and acceptance, including their exact input/output bytes. Appending later callbacks cannot reassign an earlier successful receipt. These list laws connect the actual frozen prefix to the original complete native ledger without requiring a successful Build or Finish. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection
open RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation (entry entries)

def legacyEntry : PqxdhDeploymentInterface.Entry → Option PqxdhDeploymentInterface.Entry
  | actual@⟨.inl (.inr (.create _ _)), _⟩ => some actual
  | actual@⟨.inl (.inr (.bundle _)), _⟩ => some actual
  | actual@⟨.inl (.inr (.accept _)), _⟩ => some actual
  | _ => none

theorem entry_erase (actual : RegistrationNativeInterface.Entry) : entry actual = legacyEntry actual.erase := by
  rcases actual with ⟨((coin | command) | secrecy), reply⟩
  · rfl
  · cases command <;> rfl
  · rfl

theorem entries_erase (transcript : List RegistrationNativeInterface.Entry) :
    entries transcript = (transcript.map RegistrationNativeInterface.Entry.erase).filterMap legacyEntry := by
  induction transcript with
  | nil => rfl
  | cons first rest ih =>
    simp only [entries, List.map_cons, List.filterMap_cons, ← entry_erase] at ih ⊢
    rw [ih]

private theorem kept (actual result : PqxdhDeploymentInterface.Entry) (found : legacyEntry actual = some result) : result = actual := by
  rcases actual with ⟨((coin | command) | secrecy), reply⟩
  · cases found
  · cases command <;> cases found <;> rfl
  · cases found

private theorem findSome {X : Type} (transcript : List PqxdhDeploymentInterface.Entry)
    (select : PqxdhDeploymentInterface.Entry → Option X)
    (dropped : ∀ actual, legacyEntry actual = none → select actual = none) :
    (transcript.filterMap legacyEntry).findSome? select = transcript.findSome? select := by
  induction transcript with
  | nil => rfl
  | cons first rest ih =>
    cases found : legacyEntry first with
    | none => simp only [List.filterMap_cons, found, List.findSome?_cons, dropped first found, ih]
    | some actual =>
      have same := kept first actual found
      subst actual
      simp only [List.filterMap_cons, found, List.findSome?_cons, ih]

/-- Dropping unrelated calls preserves the first exact published bundle. -/
theorem bundle (transcript : List PqxdhDeploymentInterface.Entry) (owner : Nat) :
    PqxdhDeploymentTranscript.bundleOf (transcript.filterMap legacyEntry) owner = PqxdhDeploymentTranscript.bundleOf transcript owner := by
  unfold PqxdhDeploymentTranscript.bundleOf
  apply findSome
  intro actual missing
  rcases actual with ⟨((coin | command) | secrecy), reply⟩
  · rfl
  · cases command <;> try rfl
    case bundle index => cases missing
  · rfl

/-- Dropping unrelated calls preserves the first exact successful acceptance and its raw input. -/
theorem accept (transcript : List PqxdhDeploymentInterface.Entry) (session : Nat) :
    PqxdhDeploymentTranscript.acceptOf (transcript.filterMap legacyEntry) session = PqxdhDeploymentTranscript.acceptOf transcript session := by
  unfold PqxdhDeploymentTranscript.acceptOf
  apply findSome
  intro actual missing
  rcases actual with ⟨((coin | command) | secrecy), reply⟩
  · rfl
  · cases command <;> try rfl
    case accept raw => cases missing
  · rfl

/-- Later source calls cannot replace the original first successful bundle. -/
theorem bundle_append (first rest : List PqxdhDeploymentInterface.Entry) (owner : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf first owner = some raw) :
    PqxdhDeploymentTranscript.bundleOf (first ++ rest) owner = some raw := by
  simp only [PqxdhDeploymentTranscript.bundleOf, List.findSome?_append] at found ⊢
  rw [found]
  rfl

/-- Later source calls cannot replace the original first successful Accept. -/
theorem accept_append (first rest : List PqxdhDeploymentInterface.Entry) (session : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.acceptOf first session = some raw) :
    PqxdhDeploymentTranscript.acceptOf (first ++ rest) session = some raw := by
  simp only [PqxdhDeploymentTranscript.acceptOf, List.findSome?_append] at found ⊢
  rw [found]
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.entry_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.entry_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.entries_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.entries_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.bundle' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.bundle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.accept' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.accept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.bundle_append' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.bundle_append
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.accept_append' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.accept_append
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry
/-! Literal actual Server and Beacon admission start the root-reference driver before any root reply is available. Every source identity/replay admission result, failure and divergence is preserved; successful execution returns the root-free reference capability. No caller admission or successful-root premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Spec Frame Outcome source observe drive)
open RegistrationNativePlatformPublicAdapterArchivalWordEntry (initial)

def admission (fuel : Nat) (result : RustM agreement.AgreementEffect) (word : Word) : OracleComp Spec (RustM Outcome) :=
  match result with
  | .ok phase => drive fuel ⟨phase, word⟩
  | .fail error => pure (.fail error)
  | .div => pure .div

def server (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) : OracleComp Spec (RustM Outcome) :=
  admission 9 (agreement.begin_server_agreement control status authenticated) initial

def beacon (authenticated : registration.AuthenticatedResponse) : OracleComp Spec (RustM Outcome) :=
  admission 9 (agreement.begin_beacon_agreement authenticated) initial

/-- Actual native admission and every subsequent bounded source branch are retained jointly with the same private root-map poststate, without returning any root bytes to the executable entry. -/
theorem admission_source (fuel : Nat) (result : RustM agreement.AgreementEffect) (word : Word) (roots : Roots) :
    (fun after => (observe after.2 after.1, after.2)) <$>
      (simulateQ source (admission fuel result word)).run roots =
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word result)
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel))).run roots := by
  cases result with
  | fail error => rfl
  | div => rfl
  | ok phase => exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive_source fuel ⟨phase, word⟩ roots

/-- The actual full Server admission/driver is recovered from root-reference execution for every source replay status and every reply path. -/
theorem server_source (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (roots : Roots) :
    (fun after => (observe after.2 after.1, after.2)) <$>
      (simulateQ source (server control status authenticated)).run roots =
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)).run roots :=
  admission_source 9 _ initial roots

/-- The actual full Beacon identity/binding admission and driver are recovered without a supplied successful-authentication or private-root premise. -/
theorem beacon_source (authenticated : registration.AuthenticatedResponse) (roots : Roots) :
    (fun after => (observe after.2 after.1, after.2)) <$>
      (simulateQ source (beacon authenticated)).run roots =
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run roots :=
  admission_source 9 _ initial roots

/-- No actual entry path uses the former full-root reply channel, including failed native admission. -/
theorem admission_allowed (fuel : Nat) (result : RustM agreement.AgreementEffect) (word : Word) :
    (admission fuel result word).AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed := by
  cases result with
  | fail error => trivial
  | div => trivial
  | ok phase => exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_allowed fuel ⟨phase, word⟩

/-- Root-reference admission preserves the exact all-reply one-root allowance of the original source controller. -/
theorem admission_roots (fuel : Nat) (result : RustM agreement.AgreementEffect) (word : Word) :
    (admission fuel result word).IsQueryBoundP RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.IsRoot 1 := by
  cases result with
  | fail error => trivial
  | div => trivial
  | ok phase => exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_roots fuel ⟨phase, word⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_roots

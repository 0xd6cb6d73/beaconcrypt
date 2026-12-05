-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView
/-! Executable private state of the live indexed reduction. Snapshots capture the opening client and roots before a lower callback; source traces and private KEM pools are absent from this state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request tick)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (ClientRoots)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (ClientSnapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

structure ClientState (n : Nat) (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  ledger : RegistrationNativeLedger.State
  roots : ClientRoots
  snapshots : List (ClientSnapshot n source)
  history : History source KemSK
  flag : Bool

abbrev Policy (n : Nat) (source : RegistrationNativeMldsa.Source) :=
  List PqxdhDeploymentInterface.Entry → RegistrationNativeKemServerState.State n source → Request → Bool

/-- Preserve every earlier snapshot and capture precisely the opening roots at an in-scope send. -/
noncomputable def note (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (opening : RegistrationNativeKemServerState.State n source) (before : ClientState n source KemSK) :
    List (ClientSnapshot n source) :=
  match currentScope with
  | none => before.snapshots
  | some selected => if isSend query then
      before.snapshots ++ [⟨selected, opening, before.roots (recordOwner selected.handle)⟩]
    else before.snapshots

/-- Scope positions count public record entries and actual prior reads, including absent replies. -/
noncomputable def scope (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain)
    (before : ClientState n source KemSK) : Option Scope :=
  match query with
  | .inr (.test handle left right) =>
      some ⟨handle, left, right, before.ledger.transcript.length + before.history.observations.length⟩
  | _ => none

/-- A completed lower callback advances history once and privately consumes its observations. -/
noncomputable def afterLow (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : Obs)
    (opening : RegistrationNativeKemServerState.State n source) (before : ClientState n source KemSK) : ClientState n source KemSK :=
  { before with
    roots := RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate query reply obs opening before.roots
    snapshots := note currentScope query opening before
    history := tick before.history }

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow

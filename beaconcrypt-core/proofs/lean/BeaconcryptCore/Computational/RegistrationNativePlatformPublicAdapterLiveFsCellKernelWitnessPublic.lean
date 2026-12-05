-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness
/-! Construct a symbolic witness view from the real public routing roster and retained birth metadata. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (Kind)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness (View sourceView)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (ClientSnapshot clientKernel clientLink)
variable {n : Nat} {source : RegistrationNativeMldsa.Source}

/-- The construction retains only the public KEM keys and their allocated handles. -/
structure Roster where
  keys : List PqxdhKemIndCca.MlKem768PublicKey
  handles : List Nat

def roster (owners : RegistrationNativeBeaconFrontend.State source) : Roster :=
  ⟨owners.map RegistrationNativeBeaconFrontend.Owner.kemPublic, owners.map RegistrationNativeBeaconFrontend.Owner.kemHandle⟩

private noncomputable abbrev canonical := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- This is the original earliest matching public-key/handle lookup, with the retained real Server session. -/
noncomputable def link {Root : Type} (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry)
    (scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (origin : Option (Kind × Root × Option Nat)) (entries : Roster) : Option RegistrationNativePlatformPublicAdapterLiveFsWitness.Link := do
  let session ← match scope.handle with
    | .peer _ => origin.bind (fun info => info.2.2)
    | .owner index => RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession canonical transcript index
  RegistrationNativePlatformPublicAdapterLiveFsWitness.link crypto canonical transcript entries.keys entries.handles scope.handle session

/-- The only retained root is a caller-provided symbolic reference; public matching never interprets it. -/
noncomputable def view {Root : Type} (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry)
    (scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope) (depth : Option Nat)
    (origin : Option (Kind × Root × Option Nat)) (entries : Roster) : View Root :=
  ⟨scope, depth, origin, link crypto transcript scope origin entries⟩

/-- Public routing and earliest-key selection do not depend on the representation of a root reference. -/
theorem view_map {Root Other : Type} (f : Root → Other) (crypto : Pqxdh.Crypto)
    (transcript : List PqxdhDeploymentInterface.Entry) (scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (depth : Option Nat) (origin : Option (Kind × Root × Option Nat)) (entries : Roster) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.mapRoot f (view crypto transcript scope depth origin entries) =
      view crypto transcript scope depth (origin.map (fun info => (info.1, f info.2.1, info.2.2))) entries := by
  cases found : origin <;> cases hscope : scope.handle <;> simp [view, link,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.mapRoot, hscope]

/-- Using the source roster, depth and birth values produces precisely the original source view. -/
theorem view_source (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry) (snapshot : ClientSnapshot n source) :
    view crypto transcript snapshot.scope
      ((clientKernel snapshot).map (fun current => current.refined.control.send_sequence.val))
      (snapshot.origin.map (fun origin => (origin.kind, origin.root, origin.session))) (roster snapshot.opening.beacons) =
      sourceView crypto transcript snapshot := by
  cases horigin : snapshot.origin <;> cases hscope : snapshot.scope.handle <;>
    simp [view, sourceView, link, clientLink, roster, horigin, hscope]

#guard_full_output_values view includes [link]
#guard_full_output_values link includes [RegistrationNativePlatformPublicAdapterLiveFsWitness.link]
#guard_full_output_values view excludes [RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_map


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_source

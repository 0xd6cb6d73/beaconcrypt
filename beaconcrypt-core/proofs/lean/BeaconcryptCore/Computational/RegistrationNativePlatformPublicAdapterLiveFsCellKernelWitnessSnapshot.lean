-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
/-! Capture the actual first-test opening as public routing data and a symbolic birth reference. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots mapRoots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster roster)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (ClientSnapshot clientKernel)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

structure Snapshot (Root : Type) where
  scope : Scope
  depth : Option Nat
  origin : Option (Info Root)
  publicRoster : Roster

def mapSnapshot {Root : Type} (interpret : Root → RatchetChain) (snapshot : Snapshot Root) : Snapshot RatchetChain :=
  ⟨snapshot.scope, snapshot.depth, snapshot.origin.map (fun info => ⟨info.kind, interpret info.root, info.session⟩), snapshot.publicRoster⟩

/-- The original snapshot projects to the exact control depth, birth and public roster. -/
noncomputable def sourceSnapshot (snapshot : ClientSnapshot n source) : Snapshot RatchetChain :=
  ⟨snapshot.scope, (clientKernel snapshot).map (fun current => current.refined.control.send_sequence.val),
    snapshot.origin.map (fun info => ⟨info.kind, info.root, info.session⟩), roster snapshot.opening.beacons⟩

/-- Match the original capture rule using only symbolic roots and public opening projections. -/
noncomputable def note {Root : Type} (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (depth : Option Nat) (entries : Roster)
    (roots : Roots Root) (snapshots : List (Snapshot Root)) : List (Snapshot Root) :=
  match currentScope with
  | none => snapshots
  | some selected => if isSend query then
      snapshots ++ [⟨selected, depth, roots (recordOwner selected.handle), entries⟩]
    else snapshots

/-- For every query, the symbolic capture maps to the actual source capture when its reached projections agree. -/
theorem note_source {Root : Type} (interpret : Root → RatchetChain) (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (depth : Option Nat) (entries : Roster)
    (roots : Roots Root) (snapshots : List (Snapshot Root))
    (opening : RegistrationNativeKemServerState.State n source) (before : ClientState n source KemSK)
    (prior : snapshots.map (mapSnapshot interpret) = before.snapshots.map sourceSnapshot)
    (roots_source : mapRoots interpret roots = before.roots)
    (roster_source : entries = roster opening.beacons)
    (depth_source : ∀ scope : Scope, currentScope = some scope →
      depth = (clientKernel ⟨scope, opening, none⟩).map (fun current => current.refined.control.send_sequence.val)) :
    (note currentScope query depth entries roots snapshots).map (mapSnapshot interpret) =
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note currentScope query opening before).map sourceSnapshot := by
  cases currentScope with
  | none => exact prior
  | some selected =>
    by_cases send : isSend query
    · simp only [note, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note, send, ↓reduceIte,
        List.map_append, List.map_cons, List.map_nil, prior]
      have origin := congrFun roots_source (recordOwner selected.handle)
      simp only [mapRoots] at origin
      simp [mapSnapshot, sourceSnapshot, roster_source, depth_source selected rfl, ← origin, clientKernel,
        Function.comp_def, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapInfo]
    · simpa [note, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note, send] using prior

/-- Compute the actual public link against the final transcript without exposing the retained root. -/
noncomputable def asView {Root : Type} (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : Snapshot Root) : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.View Root :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view crypto transcript snapshot.scope snapshot.depth
    (snapshot.origin.map (fun info => (info.kind, info.root, info.session))) snapshot.publicRoster

/-- Interpreting the symbolic snapshot commutes with actual public session and key routing. -/
theorem asView_map {Root : Type} (interpret : Root → RatchetChain) (crypto : Pqxdh.Crypto)
    (transcript : List PqxdhDeploymentInterface.Entry) (snapshot : Snapshot Root) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.mapRoot interpret (asView crypto transcript snapshot) =
      asView crypto transcript (mapSnapshot interpret snapshot) := by
  unfold asView
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_map]
  cases found : snapshot.origin <;> simp [mapSnapshot, found]

/-- Source snapshots give exactly the existing witness view, with no extra routing choice. -/
theorem asView_source (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : ClientSnapshot n source) :
    asView crypto transcript (sourceSnapshot snapshot) =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.sourceView crypto transcript snapshot := by
  simpa [asView, sourceSnapshot, Function.comp_def] using
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_source crypto transcript snapshot

/-- A captured symbolic snapshot with the source projection yields the identical final witness and byte gate. -/
theorem witness_source {Root Value : Type} (interpret : Root → RatchetChain)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (value : Value × RegistrationNativeLedger.State) (symbolic : Snapshot Root) (snapshot : ClientSnapshot n source)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
    (projected : mapSnapshot interpret symbolic = sourceSnapshot snapshot) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness crypto budget interpret value
      (asView crypto.crypto value.2.ledger.transcript symbolic) =
      RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness crypto budget value [snapshot] history := by
  apply RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness_source
  rw [asView_map, projected, asView_source]

#guard_full_output_values witness_source includes [asView_map, asView_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness_source]

#guard_full_output_values asView includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view]
#guard_full_output_values asView_map includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_map]
#guard_full_output_values asView_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view_source]

#guard_full_output_values note excludes [RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf, clientKernel]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.mapSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.mapSnapshot


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.sourceSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.sourceSnapshot


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView_map


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.witness_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.witness_source

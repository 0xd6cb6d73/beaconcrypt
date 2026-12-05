-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat

/-! The operational floor reads the actual slot-native Server peer controls and the public depths stored in the same client snapshots. The selected material representation changes neither control counter nor snapshot depth. These local data laws will be supplied by the actual query and constructor proofs, without a final caller invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native Kernel kernel view)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Root T : Type}

/-- Every actual installed Server peer has already consumed its first registration send. -/
def ServerFloorH (before : Native n source P) : Prop :=
  ∀ identifier current, kernel (.serverPeer identifier) before = some current →
    1 ≤ current.control.send_sequence.val

/-- Every stored Server-to-Beacon snapshot has positive sending depth. -/
def SnapFloor (before : StateG Root source KemSK) : Prop :=
  ∀ snapshot ∈ before.snapshots,
    RegistrationNativePlatformPublicAdapterLiveFsWitness.direction snapshot.scope.handle = .serverToBeacon →
    ∀ position, snapshot.depth = some position → 1 ≤ position

/-- The actual flattened state keeps both the native Server floor and the client snapshot floor. -/
def FloorR (before : CoreState n source P KemSK T × Bool) : Prop :=
  ServerFloorH before.1.2.1.1.1 ∧ SnapFloor before.1.1

/-- The exact public-owner getter floor is equivalent to the floor of every actual stored peer. -/
theorem server_table (before : Native n source P) :
    ServerFloorH before ↔ ∀ server, before.server.world.world.server = some server →
      ∀ identifier peer, server.records.server.peers identifier = some peer →
        1 ≤ peer.kernel.control.send_sequence.val := by
  constructor
  · intro held server present identifier peer found
    exact held identifier peer.kernel (by
      simp only [kernel, present, Option.bind_some, found, Option.map_some])
  · intro held identifier current found
    cases present : before.server.world.world.server with
    | none => simp only [kernel, present, Option.bind_none] at found; cases found
    | some server =>
        cases selected : server.records.server.peers identifier with
        | none => simp only [kernel, present, Option.bind_some, selected, Option.map_none] at found; cases found
        | some peer =>
            have same : peer.kernel = current := by
              simpa only [kernel, present, Option.bind_some, selected, Option.map_some, Option.some.injEq] using found
            exact same ▸ held server present identifier peer selected

/-- The actual pre-query public view reads precisely an installed peer sending counter. -/
theorem view_depth (before : Native n source P) (held : ServerFloorH before)
    (scope : Scope)
    (sending : RegistrationNativePlatformPublicAdapterLiveFsWitness.direction scope.handle = .serverToBeacon)
    (position : Nat) (found : (view before).depth scope = some position) : 1 ≤ position := by
  cases handle : scope.handle with
  | peer identifier =>
      simp only [view, handle,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner] at found
      cases present : kernel (.serverPeer identifier) before with
      | none => simp only [present, Option.map_none] at found; cases found
      | some current =>
          have same : current.control.send_sequence.val = position := by
            simpa only [present, Option.map_some, Option.some.injEq] using found
          exact same ▸ held identifier current present
  | owner index =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.direction, handle] at sending
      cases sending

/-- The literal original initial client has no stored snapshots. -/
theorem initial_snap : SnapFloor
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH (source := source) (KemSK := KemSK)) := by
  intro snapshot present
  cases present

/-- The actual low callback stores the pre-query view depth, so every newly appended peer snapshot has the native floor. -/
theorem after_low {ObsT : Type} (lastOf : ObsT → Option CellService.Handle) (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (observations : ObsT)
    (native : Native n source P) (before : StateG CellService.Handle source KemSK)
    (nativeFloor : ServerFloorH native) (snapshotFloor : SnapFloor before) :
    SnapFloor (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastOf currentScope
      query reply observations (view native) before) := by
  intro snapshot present sending position depth
  change snapshot ∈ RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note
    currentScope query (currentScope.bind (view native).depth) (view native).roster before.roots before.snapshots at present
  cases currentScope with
  | none => exact snapshotFloor snapshot present sending position depth
  | some selected =>
      by_cases sends : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query
      · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note,
          sends, ite_true, List.mem_append, List.mem_singleton] at present
        rcases present with old | same
        · exact snapshotFloor snapshot old sending position depth
        · subst snapshot
          exact view_depth native nativeFloor selected sending position depth
      · exact snapshotFloor snapshot (by
          simpa only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note,
            sends, Bool.false_eq_true, ite_false] using present) sending position depth

/-- The literal selector uses the same optional view depth and tested-handle direction. -/
theorem select_position {Value : Type} (budget : PqxdhDeploymentInterface.Budget)
    (value : Value × RegistrationNativeLedger.State)
    (opening : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.View Root)
    (selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection budget Root)
    (found : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select budget value opening = some selected) :
    opening.depth = some selected.target.depth.val ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.direction opening.scope.handle = selected.target.direction := by
  cases depth : opening.depth with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select,
        depth] at found
      cases found
  | some position =>
      cases origin : opening.origin with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select,
            depth, origin] at found
          cases found
      | some origin =>
          cases linked : opening.linked with
          | none =>
              simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select,
                depth, origin, linked] at found
              cases found
          | some linked =>
              simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select,
                depth, origin, linked] at found
              split at found
              · change (if depthFits : position < RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget
                  then _ else none) = some selected at found
                split at found
                · split at found
                  · split at found
                    · cases Option.some.inj found
                      exact ⟨rfl, rfl⟩
                    · cases found
                  · cases found
                · cases found
              · cases found

/-- Every successful Server-to-Beacon selection reads a positive depth from the original stored head snapshot. -/
theorem selection_positive {Value : Type} (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (value : Value × RegistrationNativeLedger.State) (before : StateG Root source KemSK)
    (held : SnapFloor before)
    (selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection budget Root)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH crypto budget value before = some selected)
    (sending : selected.target.direction = .serverToBeacon) : 1 ≤ selected.target.depth.val := by
  cases snapshots : before.snapshots with
  | nil =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH,
        snapshots, List.head?_nil, Option.bind_none] at found
      cases found
  | cons snapshot rest =>
      have accepted : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select budget value
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView crypto value.2.ledger.transcript snapshot) = some selected := by
        simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH,
          snapshots, List.head?_cons, Option.bind_some] using found
      have fields := select_position budget value _ selected accepted
      exact held snapshot (by simp only [snapshots, List.mem_cons, true_or, eq_self])
        (fields.2.trans sending) selected.target.depth.val fields.1

/-- The actual returned-client position cannot select the consumed Server first cell. -/
theorem position_positive {Value : Type} (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (result : Value × StateG CellService.Handle source KemSK) (held : SnapFloor result.2)
    (position : Nat)
    (found : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position crypto budget result =
      some (.serverToBeacon, position)) : 1 ≤ position := by
  cases selected : RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH crypto budget
      (result.1, result.2.ledger) result.2 with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position,
        selected, Option.map_none] at found
      cases found
  | some opening =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position,
        selected, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
      exact found.2 ▸ selection_positive crypto budget _ result.2 held opening selected found.1

/-- No positive stored Server depth is the already consumed first cell. -/
theorem position_ne_zero {Value : Type} (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (result : Value × StateG CellService.Handle source KemSK) (held : SnapFloor result.2) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position crypto budget result ≠
      some (.serverToBeacon, 0) := by
  intro found
  have positive := position_positive crypto budget result held 0 found
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.ServerFloorH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.ServerFloorH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.SnapFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.SnapFloor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.FloorR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.FloorR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.server_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.server_table

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.view_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.view_depth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.initial_snap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.initial_snap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.after_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.after_low

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.select_position' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.select_position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.selection_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.selection_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_ne_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.ServerFloorH excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.SnapFloor excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.FloorR excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.server_table excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.view_depth excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.initial_snap excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.after_low includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.view_depth]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.select_position excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.selection_positive includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.select_position]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_positive includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.selection_positive]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_ne_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.position_positive]

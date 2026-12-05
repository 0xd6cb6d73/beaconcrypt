-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/-! The live forward-secrecy client at the adversary boundary, part 1: the view interface, the Root-generic client callbacks and their low-callback laws.

The literal template client asks `Get` for the whole byte opening state on every callback and keeps byte snapshots. This module defines a Root-generic client over a view interface `VSpec Root ObsT`: `view` returns only the public opening projections (accepted count, control depth per scope, public roster) plus the token roots as `Root` values, `low` returns the callback reply with root observations, `read` returns a read decision (`policy`, `stopped`, `kem`, `value`) and `kem` reveals one KEM pool key. The client state `StateG Root` keeps the public ledger, symbolic root tables, LIB `Snapshot`s, the disclosure history and the sticky stop flag.

`low_source` is the world-free source equation for every low callback: the literal `clientLow` equals the byte instance (`Root := RatchetChain`) of the generic callback `lowG`, lowered through `lower` (one `getClient` per view or read request, as in the source), up to the state projection `proj1` (snapshots to `sourceSnapshot` via LIB `note_source`, roots re-typed). `low_natural` shows that the handle instance (`Root := CellService.Handle`, the direction-indexed handle of the cell service) realizes to the byte instance through `tau f` for every realization `f`, with no cell query and no hidden byte. The read and ledger laws, the client opacity layer and the decision projection are in `RegistrationNativePlatformPublicAdapterLiveFsHandleClient`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret History RecordOwner tick)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots last toObs)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot mapSnapshot sourceSnapshot)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster roster)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (clientKernel)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (ClientRoots RootInfo lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)

abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec

/-! ### View interface and generic client -/

structure View (Root : Type) where
  parsed : Nat
  depth : Scope → Option Nat
  roster : Roster
  tokens : Nat → Option Root

def mapView {Root : Type} (f : Root → RatchetChain) (view : View Root) : View RatchetChain :=
  ⟨view.parsed, view.depth, view.roster, fun handle => (view.tokens handle).map f⟩

inductive VQuery where
  | view
  | low (parsed : Nat) (query : Low.Domain)
  | read (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
  | kem (handle : Nat)

inductive ReadReply (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  | policy
  | stopped
  | kem (handle : Option Nat)
  | value (reply : Option (Secret source KemSK))

def VSpec (Root ObsT : Type) (source : RegistrationNativeMldsa.Source) (KemSK : Type) : OracleSpec VQuery
  | .view => View Root
  | .low _ query => Low.Range query × ObsT
  | .read _ _ => ReadReply source KemSK
  | .kem _ => Option KemSK

variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}

structure StateG (Root : Type) (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  ledger : RegistrationNativeLedger.State
  roots : Roots Root
  snapshots : List (Snapshot Root)
  history : History source KemSK
  flag : Bool

def mapInfo {Root : Type} (f : Root → RatchetChain) (info : Info Root) : Info RatchetChain :=
  ⟨info.kind, f info.root, info.session⟩

def mapRoots {Root : Type} (f : Root → RatchetChain) (roots : Roots Root) : Roots RatchetChain :=
  fun owner => (roots owner).map (mapInfo f)

def projC {Root : Type} (f : Root → RatchetChain) (s : StateG Root source KemSK) : StateG RatchetChain source KemSK :=
  ⟨s.ledger, mapRoots f s.roots, s.snapshots.map (mapSnapshot f), s.history, s.flag⟩

/-- Finish update from the last observed root value (generic form of `finishUpdate`). -/
def finishG {Root : Type} (index : Nat) (reply : Option Pqxdh.Bytes) (lastValue : Option Root) (before : Roots Root) :
    Roots Root :=
  match reply with
  | none => before
  | some _ => Function.update before (.beacon index) (lastValue.map fun root => ⟨.beacon, root, none⟩)

/-- Generic table update (Build from the consumed token root, Finish from the last observed root). -/
noncomputable def updateG {Root : Type} :
    (query : Low.Domain) → Low.Range query → Option Root → (Nat → Option Root) → Roots Root → Roots Root
  | .inl (.inr (.build handle _)), reply, _, tokens, before =>
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build handle reply (tokens handle) before
  | .inl (.inr (.finish index _)), reply, lastValue, _, before => finishG index reply lastValue before
  | _, _, _, _, before => before

noncomputable def afterLowG {Root ObsT : Type} (lastOf : ObsT → Option Root) (currentScope : Option Scope)
    (query : Low.Domain) (reply : Low.Range query) (obs : ObsT) (view : View Root) (before : StateG Root source KemSK) :
    StateG Root source KemSK :=
  ⟨before.ledger, updateG query reply (lastOf obs) view.tokens before.roots,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query
      (currentScope.bind view.depth) view.roster before.roots before.snapshots,
    tick before.history, before.flag⟩

/-- The generic low callback: one view query, one low query, private update. -/
noncomputable def lowG {Root ObsT : Type} (lastOf : ObsT → Option Root) (currentScope : Option Scope) :
    QueryImpl Low (StateT (StateG Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK))) :=
  fun query before => do
    let view ← (VSpec Root ObsT source KemSK).query .view
    let result ← (VSpec Root ObsT source KemSK).query (.low view.parsed query)
    pure (result.1, afterLowG lastOf currentScope query result.1 result.2 view before)

/-- Continuation of a read after the read decision: policy and cell stops raise the sticky flag. -/
noncomputable def readK {Root ObsT : Type} (refused : Option Nat) (request : Request) (before : StateG Root source KemSK) :
    ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) (Option (Secret source KemSK) × StateG Root source KemSK)
  | .policy => pure (none, { before with flag := true })
  | .stopped => pure (none, { before with flag := true })
  | .kem handle => do
      let reply ← match handle with
        | none => pure none
        | some handle => if refused = some handle then pure none else
            Option.map Secret.kem <$> (VSpec Root ObsT source KemSK).query (.kem handle)
      pure (reply, { before with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply before.history })
  | .value reply =>
      pure (reply, { before with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply before.history })

noncomputable def readG {Root ObsT : Type} (refused : Option Nat) (request : Request) :
    StateT (StateG Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK)) (Option (Secret source KemSK)) :=
  fun before => (VSpec Root ObsT source KemSK).query (.read before.ledger.ledger.transcript request) >>= readK refused request before

/-! ### Byte lowering and the world-free source equations (T1 + T2a) -/

noncomputable def sourceView (opening : RegistrationNativeKemServerState.State n source) : View RatchetChain :=
  ⟨opening.parsedAccepts,
    fun scope => (clientKernel ⟨scope, opening, none⟩).map (fun current => current.refined.control.send_sequence.val),
    roster opening.beacons, RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening⟩

noncomputable def kemOf (opening : RegistrationNativeKemServerState.State n source) (index : Nat) : Option Nat :=
  (opening.beacons[index]?).bind fun owner =>
    if RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner then some owner.kemHandle else none

noncomputable def readOf (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (opening : RegistrationNativeKemServerState.State n source) : ReadReply source KemSK :=
  if policy transcript opening request then .policy else
    match request with
    | .beacon index .kem => .kem (kemOf opening index)
    | request => .value (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
        (RegistrationNativeKemServerState.toNative opening PqxdhLiveKemBirth.empty))

/-- Byte lowering of the view interface onto the literal template interface: every view and read query is one `Get`. -/
noncomputable def lower (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) :
    QueryImpl (VSpec RatchetChain Obs source KemSK) (OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)))
  | .view => sourceView <$> RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
  | .low parsed query => (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inl (parsed, query)))
  | .read transcript request => readOf created credential policy transcript request <$>
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
  | .kem handle => (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inr handle)

def unmap (roots : ClientRoots) : Roots RatchetChain :=
  fun owner => (roots owner).map fun info => ⟨info.kind, info.root, info.session⟩

/-- World-free state projection of the literal client: snapshots to their LIB projections, roots re-typed. -/
noncomputable def proj1 (s : ClientState n source KemSK) : StateG RatchetChain source KemSK :=
  ⟨s.ledger, unmap s.roots, s.snapshots.map sourceSnapshot, s.history, s.flag⟩

private theorem mapRoots_unmap (roots : ClientRoots) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapRoots id (unmap roots) = roots := by
  funext owner
  cases h : roots owner <;> simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapRoots, unmap, h,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapInfo]

private theorem mapSnapshot_id (snapshot : Snapshot RatchetChain) : mapSnapshot id snapshot = snapshot := by
  obtain ⟨scope, depth, origin, roster⟩ := snapshot
  cases origin <;> rfl

private theorem roots_source (query : Low.Domain) (reply : Low.Range query) (obs : Obs)
    (opening : RegistrationNativeKemServerState.State n source) (roots : ClientRoots) :
    unmap (RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate query reply obs opening roots) =
      updateG query reply (lastFixed obs) (RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening) (unmap roots) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · rename_i handle request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .serverPeer response.keyId <;>
          simp [unmap, updateG, RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build, same, Function.comp_def]
    · rename_i index request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .beacon index <;>
          simp [unmap, updateG, finishG, RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate, same, Function.comp_def]
  · rfl

private theorem after_source (currentScope : Option Scope) (query : Low.Domain) (reply : Low.Range query) (obs : Obs)
    (opening : RegistrationNativeKemServerState.State n source) (before : ClientState n source KemSK) :
    proj1 (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow currentScope query reply obs opening before) =
      afterLowG lastFixed currentScope query reply obs (sourceView opening) (proj1 before) := by
  have hid : mapSnapshot (Root := RatchetChain) id = id := funext mapSnapshot_id
  have snap := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note_source id currentScope query
    (currentScope.bind (sourceView opening).depth) (roster opening.beacons) (unmap before.roots)
    (before.snapshots.map sourceSnapshot) opening before
    (by rw [hid, List.map_id]) (mapRoots_unmap before.roots) rfl
    (fun scope same => by subst same; rfl)
  rw [hid, List.map_id] at snap
  simp only [proj1, afterLowG, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow, roots_source]
  rw [← snap]
  rfl

/-- T1 + T2a for every low callback: the literal callback is the lowered byte instance of the generic callback. -/
theorem low_source (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (currentScope : Option Scope) (query : Low.Domain) (before : ClientState n source KemSK) :
    Prod.map id proj1 <$> (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope query).run before =
      simulateQ (lower created credential policy) ((lowG lastFixed currentScope query).run (proj1 before)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow, lowG, StateT.run, simulateQ_bind,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure, map_bind, map_pure,
    lower, bind_map_left]
  congr 1
  funext opening
  congr 1
  funext result
  simp only [Prod.map_apply, id_eq, after_source]

/-! ### Handle naturality (T2b): the handle instance realizes to the byte instance -/

open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- Answer a byte view request by the handle request and realize its reply. -/
noncomputable def tau (f : Handle → RatchetChain) :
    QueryImpl (VSpec RatchetChain Obs source KemSK) (OracleComp (VSpec Handle (List (Option Handle)) source KemSK))
  | .view => mapView f <$> (VSpec Handle (List (Option Handle)) source KemSK).query .view
  | .low parsed query => (fun result => (result.1, toObs f result.2)) <$>
      (VSpec Handle (List (Option Handle)) source KemSK).query (.low parsed query)
  | .read transcript request => (VSpec Handle (List (Option Handle)) source KemSK).query (.read transcript request)
  | .kem handle => (VSpec Handle (List (Option Handle)) source KemSK).query (.kem handle)

private theorem update_natural {Root : Type} (f : Root → RatchetChain) (query : Low.Domain) (reply : Low.Range query)
    (lastValue : Option Root) (tokens : Nat → Option Root) (roots : Roots Root) :
    updateG query reply (lastValue.map f) (fun handle => (tokens handle).map f) (mapRoots f roots) =
      mapRoots f (updateG query reply lastValue tokens roots) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · rename_i handle request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .serverPeer response.keyId <;>
          simp [updateG, mapRoots, mapInfo, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
            same, Option.map_map, Function.comp_def]
    · rename_i index request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .beacon index <;>
          simp [updateG, finishG, mapRoots, mapInfo, same, Option.map_map, Function.comp_def]
  · rfl

private theorem note_natural {Root : Type} (f : Root → RatchetChain) (currentScope : Option Scope) (query : Low.Domain)
    (depth : Option Nat) (entries : Roster) (roots : Roots Root) (snapshots : List (Snapshot Root)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        (mapRoots f roots) (snapshots.map (mapSnapshot f)) =
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        roots snapshots).map (mapSnapshot f) := by
  cases currentScope with
  | none => rfl
  | some selected =>
    by_cases send : isSend query
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, mapRoots, mapSnapshot]
      rfl
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send]

private theorem after_natural (f : Handle → RatchetChain) (currentScope : Option Scope) (query : Low.Domain)
    (reply : Low.Range query) (obs : List (Option Handle)) (view : View Handle) (s : StateG Handle source KemSK) :
    afterLowG lastFixed currentScope query reply (toObs f obs) (mapView f view) (projC f s) =
      projC f (afterLowG last currentScope query reply obs view s) := by
  simp only [afterLowG, projC, mapView, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last_source,
    update_natural, note_natural]

/-- T2b for every low callback (no cell query, no hidden byte): the `natural` premise of `Layer.stacked`. -/
theorem low_natural (f : Handle → RatchetChain) (currentScope : Option Scope) (query : Low.Domain)
    (s : StateG Handle source KemSK) :
    simulateQ (tau f) ((lowG lastFixed currentScope query).run (projC f s)) =
      Prod.map id (projC f) <$> (lowG last currentScope query).run s := by
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    simulateQ_pure, map_bind, map_pure, tau, bind_map_left]
  congr 1
  funext view
  congr 1
  funext result
  simp only [Prod.map_apply, id_eq, after_natural]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.Low' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.Low
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapInfo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapInfo
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapRoots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.mapRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.projC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.projC
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.finishG' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.finishG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lowG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.sourceView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.sourceView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.kemOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.kemOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.unmap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.unmap
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.proj1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.proj1
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.low_natural

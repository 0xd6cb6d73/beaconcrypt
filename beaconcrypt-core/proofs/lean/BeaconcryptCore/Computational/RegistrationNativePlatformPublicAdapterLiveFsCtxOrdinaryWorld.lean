-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
/-! Ordinary routing executes on the persistent opaque Slot World. Primitive counts/cache remain in the private source service and are absent from the executable World. The actual owner roster, peer metadata, raw attempts, failed-writer frames and nonce-stop flag remain together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld
open RegistrationNativePlatformPublicAdapterLiveFsCtxCell (Kernel)
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls (Spec M ControllerState calls)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic (State)

/-- Only the private service owns the authoritative primitive state. -/
def publicWorld (before : State Kernel) : State Kernel :=
  {before with primitive := (PqxdhRecordLiftWorld.Counts.empty, ∅)}

/-- Source reconstruction supplies the actual primitive state once; no second cache is evolved. -/
noncomputable def restore {n : Nat} (interpret : Kernel → ConcreteRatchetKernel)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : State Kernel) : PqxdhRecordLiftWorld.State n :=
  {RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native interpret before with primitive}

/-- Projection followed by private restoration keeps every source field and exactly its original authoritative primitive state. -/
theorem restore_projection {n : Nat} (interpret : Kernel → ConcreteRatchetKernel) (before : State Kernel) :
    restore (n := n) interpret before.primitive (publicWorld before) =
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native interpret before := by
  cases before
  rfl

/-- Frame attempts are public protected payloads; writer failure does not remove the reached attempt. -/
def produce (tag : PqxdhDeploymentInterface.FrameTag) (frames : List RawCtxReceive.DecodedFrame)
    (before : State Kernel) : State Kernel :=
  {before with produced := before.produced ++ frames.map fun frame => (tag, frame)}

private def absentServer (query : RawCtxServerMixed.SourceSpec.Domain) : RawCtxServerMixed.SourceSpec.Range query :=
  match query with
  | .inl _ => none
  | .inr _ => .None

/-- The actual stored-AD Server routing consumes the same opaque kernel and callback replies. -/
noncomputable def serverStep (crypto : Pqxdh.Crypto) (slot : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) : StateT (State Kernel) M (RawCtxServerMixed.SourceSpec.Range query) := fun before => do
  modify fun current : ControllerState => {current with frames := []}
  match before.server with
  | none => pure (absentServer query, publicWorld before)
  | some server =>
    let result ← (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
      (RawCtxChainOwner.ownerImpl (calls crypto slot)) PqxdhRefinement.absBytes (fun _ : Unit => server.sender) route decode query).run server.records
    let reached : ControllerState ← get
    pure (result.1, produce (PqxdhDeploymentNative.serverTag query) reached.frames
      {publicWorld before with server := some {server with records := result.2}})

/-- The actual Beacon phase and raw-attempt routing retains absent/inactive behavior and the consumed opaque kernel on all replies. -/
noncomputable def beaconStep (crypto : Pqxdh.Crypto) (slot : Nat) (decode : RawCtxReceive.FrameDecoder)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) : StateT (State Kernel) M (RawCtxMixedOwner.SourceSpec.Range query) := fun before => do
  modify fun current : ControllerState => {current with frames := []}
  match before.owners[owner]? with
  | none => pure (PqxdhDeploymentNative.absent query, publicWorld before)
  | some phase =>
    let result ← (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
      (RawCtxChainOwner.ownerImpl (calls crypto slot)) decode query).run (phase, before.ownerRaw owner)
    let reached : ControllerState ← get
    pure (result.1, produce (PqxdhDeploymentNative.beaconTag owner) reached.frames
      {publicWorld before with
        owners := before.owners.set owner result.2.1
        ownerRaw := Function.update before.ownerRaw owner result.2.2})

noncomputable def handler (crypto : Pqxdh.Crypto) (slot : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (StateT (State Kernel) M)
  | .inl (.inl input) => serverStep crypto slot route decode (.inl input)
  | .inl (.inr raw) => serverStep crypto slot route decode (.inr raw)
  | .inr (owner, .inl plaintext) => beaconStep crypto slot decode owner (.inl plaintext)
  | .inr (owner, .inr raw) => beaconStep crypto slot decode owner (.inr raw)

#guard_full_output_values handler excludes [restore, RawCtxSelectedMessageKey.interpret,
  RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.publicWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.publicWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.restore_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.restore_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.produce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.produce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.serverStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.serverStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.beaconStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.beaconStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.handler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.handler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler]

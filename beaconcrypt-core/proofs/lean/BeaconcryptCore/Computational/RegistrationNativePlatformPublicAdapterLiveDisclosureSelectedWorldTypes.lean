-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInterface
import BeaconcryptCore.Computational.RawCtxGenericServerNative
/-! The complete cache-free ongoing World stores opaque selected-message slots in every live ratchet. Interpreting those slots changes only installed kernels; assigned routes, metadata, phases, raw attempts, produced frames, persistent seed table and effect counters are retained. Known lifting represents existing native material literally, including byte aliases. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
variable {n : Nat}

abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
abbrev Peer := RawCtxGenericRoleStorage.Peer Kernel (Array U8 151#usize)
abbrev Records := RawCtxGenericRoleStorage.ServerState Kernel Unit (Array U8 151#usize)

structure Server where
  sender : U64
  records : Records

inductive Phase where
  | inactive (phase : InactivePhase)
  | established (shell : BeaconShell) (kernel : Kernel)

structure State (n : Nat) where
  server : Option Server
  owners : List Phase
  ownerRaw : Nat → Nat
  produced : List (PqxdhDeploymentInterface.FrameTag × PqxdhDeploymentNative.Frame)
  seeds : PqxdhRecordLiftLazyTable.State (PqxdhRecordLiftWorld.SeedSpec n)
  used : Slot n → Role → Bool
  effects : EffectKind → Nat

def knownKernel (kernel : ConcreteRatchetKernel) : Kernel :=
  RawCtxMaterialInterpretation.mapRefined RawCtxSelectedMessageKey.Slot.known kernel.refined

def nativeServer (key : RootOutput) (server : Server) : PqxdhRecordLiftWorld.Server :=
  ⟨server.sender, RawCtxGenericRoleStorage.nativeServer (RawCtxSelectedMessageReveals.nativeKernel key) server.records⟩

def knownServer (server : PqxdhRecordLiftWorld.Server) : Server :=
  ⟨server.sender, RawCtxGenericRoleStorage.fromServer knownKernel server.records⟩

def nativePhase (key : RootOutput) : Phase → PqxdhRecordLiftBeacon.Phase
  | .inactive phase => .inactive phase
  | .established shell kernel => .established shell (RawCtxSelectedMessageReveals.nativeKernel key kernel)

def knownPhase : PqxdhRecordLiftBeacon.Phase → Phase
  | .inactive phase => .inactive phase
  | .established shell kernel => .established shell (knownKernel kernel)

def native (key : RootOutput) (before : State n) : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n :=
  ⟨before.server.map (nativeServer key), before.owners.map (nativePhase key), before.ownerRaw,
    before.produced, before.seeds, before.used, before.effects⟩

def known (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) : State n :=
  ⟨before.server.map knownServer, before.owners.map knownPhase, before.ownerRaw,
    before.produced, before.seeds, before.used, before.effects⟩

def initial : State n := known (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase PqxdhRecordLiftWorld.initial)

/-- Existing full native material is interpreted literally after opaque known lifting. -/
theorem known_kernel (key : RootOutput) (kernel : ConcreteRatchetKernel) :
    RawCtxSelectedMessageReveals.nativeKernel key (knownKernel kernel) = kernel := by
  unfold RawCtxSelectedMessageReveals.nativeKernel knownKernel
  rw [RawCtxSelectedMessageKey.known_kernel]

/-- The complete Server round trip retains every peer, including equal-identity and equal-material aliases. -/
theorem known_server (key : RootOutput) (server : PqxdhRecordLiftWorld.Server) :
    nativeServer key (knownServer server) = server := by
  cases server with
  | mk sender records =>
    dsimp only [nativeServer, knownServer]
    rw [RawCtxGenericRoleStorage.server_roundtrip knownKernel (RawCtxSelectedMessageReveals.nativeKernel key) (known_kernel key)]

/-- Inactive variants and the established Beacon shell retain all original fields. -/
theorem known_phase (key : RootOutput) (phase : PqxdhRecordLiftBeacon.Phase) : nativePhase key (knownPhase phase) = phase := by
  cases phase with
  | inactive phase => rfl
  | established shell kernel => simp only [knownPhase, nativePhase, known_kernel]

/-- Known lifting is a complete source-state representation map, not a distributional or freshness premise. -/
theorem known_world (key : RootOutput) (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    native key (known before) = before := by
  cases before
  simp only [native, known, Option.map_map, List.map_map, Function.comp_def, known_server, known_phase,
    Option.map_id', List.map_id']

def selectedKernel (owner : RecordOwner) (before : State n) : Option Kernel :=
  match owner with
  | .serverPeer keyId => do return (← (← before.server).records.server.peers keyId).kernel
  | .beacon index => do
      match ← before.owners[index]? with
      | .inactive _ => none
      | .established _ kernel => some kernel

def currentKernel (owner : RecordOwner) (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) : Option ConcreteRatchetKernel :=
  match owner with
  | .serverPeer keyId => do return (← (← before.server).records.server.peers keyId).kernel
  | .beacon index => do
      match ← before.owners[index]? with
      | .inactive _ => none
      | .established _ kernel => some kernel

/-- Mutable selection reaches the identical assigned Server peer or established Beacon under native interpretation. -/
theorem selected_native (key : RootOutput) (owner : RecordOwner) (before : State n) :
    currentKernel owner (native key before) = (selectedKernel owner before).map (RawCtxSelectedMessageReveals.nativeKernel key) := by
  cases owner with
  | serverPeer keyId =>
    cases found : before.server with
    | none => simp [currentKernel, selectedKernel, native, found]
    | some server =>
      cases peer : server.records.server.peers keyId <;>
        simp [currentKernel, selectedKernel, native, nativeServer, RawCtxGenericRoleStorage.nativeServer, found, peer]
  | beacon index =>
    cases found : before.owners[index]? with
    | none => simp [currentKernel, selectedKernel, native, found]
    | some phase => cases phase <;> simp [currentKernel, selectedKernel, native, nativePhase, found]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.known_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.selected_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.selected_native

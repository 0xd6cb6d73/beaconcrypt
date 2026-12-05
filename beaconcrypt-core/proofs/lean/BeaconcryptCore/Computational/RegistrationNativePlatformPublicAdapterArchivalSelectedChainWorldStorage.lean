-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeaconTypes
import BeaconcryptCore.Computational.PqxdhRecordLiftWorld
import BeaconcryptCore.Computational.RawCtxSelectedChain
/-! Kernel-parametric storage of the complete original record World. Native interpretation changes only ratchet kernels and retains every source cache, seed, owner position, raw attempt and effect counter. These are operational correspondence data; the valued seed cache and other private source fields are not a cryptographic observer interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase nativePhase)
variable {n : Nat} {Kernel : Type}

abbrev Records (Kernel : Type) := RawCtxGenericRoleStorage.ServerState Kernel Unit (Array U8 151#usize)

structure Server (Kernel : Type) where
  sender : U64
  records : Records Kernel

structure State (n : Nat) (Kernel : Type) where
  server : Option (Server Kernel)
  owners : List (Phase Kernel)
  ownerRaw : Nat → Nat
  produced : List (PqxdhDeploymentInterface.FrameTag × PqxdhDeploymentNative.Frame)
  primitive : PqxdhRecordLiftWorld.Primitive
  seeds : PqxdhRecordLiftLazyTable.State (PqxdhRecordLiftWorld.SeedSpec n)
  used : Slot n → Role → Bool

def nativeServer (interpret : Kernel → ConcreteRatchetKernel) (server : Server Kernel) : PqxdhRecordLiftWorld.Server :=
  ⟨server.sender, RawCtxGenericRoleStorage.nativeServer interpret server.records⟩

def native (interpret : Kernel → ConcreteRatchetKernel) (before : State n Kernel) : PqxdhRecordLiftWorld.State n :=
  ⟨before.server.map (nativeServer interpret), before.owners.map (nativePhase interpret), before.ownerRaw,
    before.produced, before.primitive, before.seeds, before.used⟩

def fromServer (represent : ConcreteRatchetKernel → Kernel) (server : PqxdhRecordLiftWorld.Server) : Server Kernel :=
  ⟨server.sender, RawCtxGenericRoleStorage.fromServer represent server.records⟩

def fromPhase (represent : ConcreteRatchetKernel → Kernel) : PqxdhRecordLiftBeacon.Phase → Phase Kernel
  | .inactive phase => .inactive phase
  | .established shell kernel => .established shell (represent kernel)

def fromWorld (represent : ConcreteRatchetKernel → Kernel) (before : PqxdhRecordLiftWorld.State n) : State n Kernel :=
  ⟨before.server.map (fromServer represent), before.owners.map (fromPhase represent), before.ownerRaw,
    before.produced, before.primitive, before.seeds, before.used⟩

/-- Replacing all live kernels leaves every original source analysis and cache coordinate intact. -/
theorem native_fields (interpret : Kernel → ConcreteRatchetKernel) (before : State n Kernel) :
    (native interpret before).ownerRaw = before.ownerRaw ∧
    (native interpret before).produced = before.produced ∧
    (native interpret before).primitive = before.primitive ∧
    (native interpret before).seeds = before.seeds ∧
    (native interpret before).used = before.used := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A representation of individual kernels lifts to the complete assigned-peer map without an identity-injectivity premise. -/
theorem server_roundtrip (represent : ConcreteRatchetKernel → Kernel) (interpret : Kernel → ConcreteRatchetKernel)
    (realized : ∀ kernel, interpret (represent kernel) = kernel) (before : PqxdhRecordLiftWorld.Server) :
    nativeServer interpret (fromServer represent before) = before := by
  cases before with
  | mk sender records =>
    dsimp only [nativeServer, fromServer]
    rw [RawCtxGenericRoleStorage.server_roundtrip represent interpret realized]

/-- Every inactive phase and full established Beacon shell survives the same representation. -/
theorem phase_roundtrip (represent : ConcreteRatchetKernel → Kernel) (interpret : Kernel → ConcreteRatchetKernel)
    (realized : ∀ kernel, interpret (represent kernel) = kernel) (before : PqxdhRecordLiftBeacon.Phase) :
    nativePhase interpret (fromPhase represent before) = before := by
  cases before <;> simp only [fromPhase, nativePhase, realized]

/-- Individual kernel representation is sufficient for an exact full original World round trip. -/
theorem world_roundtrip (represent : ConcreteRatchetKernel → Kernel) (interpret : Kernel → ConcreteRatchetKernel)
    (realized : ∀ kernel, interpret (represent kernel) = kernel) (before : PqxdhRecordLiftWorld.State n) :
    native interpret (fromWorld represent before) = before := by
  cases before
  simp only [native, fromWorld, Option.map_map, List.map_map, Function.comp_def,
    server_roundtrip represent interpret realized, phase_roundtrip represent interpret realized,
    Option.map_id', List.map_id']

/-- Hiding all live byte aliases preserves the complete actual World as an operational comparison. It does not prove independence of any retained source field. -/
theorem rebase (target : RatchetChain) (before : PqxdhRecordLiftWorld.State n) :
    native (RawCtxSelectedChain.nativeKernel target) (fromWorld (RawCtxSelectedChain.rebase target) before) = before :=
  world_roundtrip (RawCtxSelectedChain.rebase target) (RawCtxSelectedChain.nativeKernel target)
    (RawCtxSelectedChain.native_rebase target) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.server_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.server_roundtrip

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.phase_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.phase_roundtrip

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.world_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.world_roundtrip

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.rebase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.rebase

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
/-! The executable opaque-chain World omits the auxiliary lazy seed table and role-use bits. Private source restoration supplies their empty initial values. The source-field certificates needed for reconstruction are separately derived from actual initialization and execution; this projection is not a distributional independence assertion for the retained primitive or operational state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (Server)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)
variable {n : Nat} {Kernel : Type}

structure State (Kernel : Type) where
  server : Option (Server Kernel)
  owners : List (Phase Kernel)
  ownerRaw : Nat → Nat
  produced : List (PqxdhDeploymentInterface.FrameTag × PqxdhDeploymentNative.Frame)
  primitive : PqxdhRecordLiftWorld.Primitive

def erase (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.State n Kernel) : State Kernel :=
  ⟨before.server, before.owners, before.ownerRaw, before.produced, before.primitive⟩

def privateState (before : State Kernel) : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.State n Kernel :=
  ⟨before.server, before.owners, before.ownerRaw, before.produced, before.primitive,
    PqxdhRecordLiftLazyTable.initial, fun _ _ => false⟩

def native (interpret : Kernel → ConcreteRatchetKernel) (before : State Kernel) : PqxdhRecordLiftWorld.State n :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret (privateState before)

theorem erase_private (before : State Kernel) : erase (privateState (n := n) before) = before := by
  cases before
  rfl

theorem private_erase (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.State n Kernel)
    (seeds : before.seeds = PqxdhRecordLiftLazyTable.initial)
    (unused : ∀ slot role, before.used slot role = false) : privateState (erase before) = before := by
  have used : before.used = fun _ _ => false := funext fun slot => funext fun role => unused slot role
  cases before
  simp_all only [erase, privateState]

theorem native_source (represent : ConcreteRatchetKernel → Kernel) (interpret : Kernel → ConcreteRatchetKernel)
    (realized : ∀ kernel, interpret (represent kernel) = kernel) (before : PqxdhRecordLiftWorld.State n)
    (seeds : before.seeds = PqxdhRecordLiftLazyTable.initial)
    (unused : ∀ slot role, before.used slot role = false) :
    native interpret (erase (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromWorld represent before)) = before := by
  unfold native
  rw [private_erase _ seeds unused]
  exact RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.world_roundtrip represent interpret realized before

theorem native_fields (interpret : Kernel → ConcreteRatchetKernel) (before : State Kernel) :
    (native (n := n) interpret before).primitive = before.primitive ∧
    (native (n := n) interpret before).produced = before.produced ∧
    (native (n := n) interpret before).seeds = PqxdhRecordLiftLazyTable.initial ∧
    ∀ slot role, (native (n := n) interpret before).used slot role = false := ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.erase_private' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.erase_private

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.private_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.private_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native_fields

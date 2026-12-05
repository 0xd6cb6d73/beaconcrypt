-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallWriters
/-! Installing a reached opaque kernel preserves the complete original record World, including prior seeds, used slots, raw attempts and primitive counters. Every attempt retains the original administrative charge and refusal branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open PqxdhRecordLiftInterface
variable {n : Nat}

/-- Known Server installation retains its original vacancy test and complete charged source poststate under any kernel interpretation. -/
theorem server_install_world (interpret : KernelH → ConcreteRatchetKernel)
    (keyId : U64) (binding : PeerBinding) (kernel : KernelH) (before : WorldH n) :
    (PqxdhRecordLiftWorld.effects (.inr (.installServer keyId binding (.known (interpret kernel))))).run
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret before) =
      pure ((installServerKernelH keyId binding kernel before).1,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret (installServerKernelH keyId binding kernel before).2) := by
  cases found : before.server with
  | none =>
      simp [installServerKernelH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
        PqxdhRecordLiftWorld.installServer, StateT.run, chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found]
  | some existing =>
      cases vacant : existing.records.server.peers keyId with
      | none =>
          simp [installServerKernelH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
            PqxdhRecordLiftWorld.installServer, StateT.run, chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind,
            PqxdhRecordLiftWorld.Unused, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer, RawCtxGenericRoleStorage.nativeServer,
            found, vacant, PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.markUsed]
          change (pure (true, _) : ProbComp (Bool × PqxdhRecordLiftWorld.State n)) = pure (true, _)
          congr 8
          funext kid
          by_cases same : kid = keyId <;> simp [same]
      | some peer =>
          simp [installServerKernelH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
            PqxdhRecordLiftWorld.installServer, StateT.run, chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind,
            PqxdhRecordLiftWorld.Unused, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer, RawCtxGenericRoleStorage.nativeServer,
            found, vacant]

/-- Known Beacon installation keeps the exact initSent guard, complete shell and charged source World including its prior receive count. -/
theorem beacon_install_world (interpret : KernelH → ConcreteRatchetKernel)
    (owner : Nat) (shell : BeaconShell) (kernel : KernelH) (before : WorldH n) :
    (PqxdhRecordLiftWorld.effects (.inr (.installBeacon owner shell (.known (interpret kernel))))).run
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret before) =
      pure ((installBeaconKernelH owner shell kernel before).1,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret (installBeaconKernelH owner shell kernel before).2) := by
  cases found : before.owners[owner]? with
  | none =>
      simp [installBeaconKernelH, beaconReadyH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
        PqxdhRecordLiftWorld.installBeacon, StateT.run, chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind,
        PqxdhRecordLiftWorld.BeaconReady, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found]
  | some phase =>
      cases phase with
      | inactive phase =>
          cases phase <;> simp [installBeaconKernelH, beaconReadyH, PqxdhRecordLiftWorld.effects,
            PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.installBeacon, StateT.run,
            chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind, PqxdhRecordLiftWorld.BeaconReady,
            PqxdhRecordLiftWorld.Unused, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found,
            RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase,
            PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.markUsed, List.map_set]
          all_goals rfl
      | established shell kernel =>
          simp [installBeaconKernelH, beaconReadyH, PqxdhRecordLiftWorld.effects,
            PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.installBeacon, StateT.run,
            chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind, PqxdhRecordLiftWorld.BeaconReady,
            RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase]

variable {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The original native capability lift is precisely its bare World operation inside the full byte Word carrier. -/
theorem byte_capability_native (query : (CapabilitySpec n).Domain) :
    (byteLocalWork (RegistrationNativePlatformServerCompletion.capability
      RegistrationNativePlatformMldsaProgram.coins query) :
      StateT (StateB n source P KemSK) ProbComp ((CapabilitySpec n).Range query)) = byteWorld (.inr query) := by
  rw [RegistrationNativePlatformServerCompletion.capability, byte_native_local]
  funext before
  simp only [byteEnvironmentWork, RegistrationWorldServerCompletion.capability, byteWorld,
    StateT.run, Functor.map_map]
  rfl

/-- The actual reached Server kernel is installed through the original full-state source capability, including every refusal and charge. -/
theorem install_kernel_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (keyId : U64) (binding : PeerBinding)
    (kernel : KernelH) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((installKernelH keyId binding kernel).run before) =
      (byteLocalWork (RegistrationNativePlatformServerCompletion.capability
        RegistrationNativePlatformMldsaProgram.coins
        (.installServer keyId binding (.known (renderKernel crypto root kernel))))).run
          (projW crypto root before) := by
  rw [byte_capability_native]
  have initial : (renderNative crypto root before.1.1).1.server.world.world.1 =
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (renderKernel crypto root) before.1.1.server.world.world := rfl
  have compared := congrArg (fun work => (fun result => (result.1,
    ((({(projW crypto root before).1.1.1 with server := {(projW crypto root before).1.1.1.server with
      world := {(projW crypto root before).1.1.1.server.world with
        world := (result.2, (projW crypto root before).1.1.1.server.world.world.2)}}},
        (projW crypto root before).1.1.2), (projW crypto root before).1.2), (projW crypto root before).2))) <$> work)
    (server_install_world (renderKernel crypto root) keyId binding kernel before.1.1.server.world.world)
  simpa only [installKernelH, worldWorkH, nativeWorkH, StateT.run, simulateQ_map,
    simulateQ_pure, map_pure, Functor.map_map, byteWorld, Prod.map_def, id_eq,
    projW, renderWord, native_world_render, initial] using compared.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.server_install_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.server_install_world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_install_world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_capability_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_capability_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.install_kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.install_kernel_source

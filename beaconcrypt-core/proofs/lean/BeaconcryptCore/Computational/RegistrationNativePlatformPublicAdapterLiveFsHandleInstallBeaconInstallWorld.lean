-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconKdfCallbacks
/-! Physical Beacon installation retains every original charged refusal, exact initSent guard and complete World state under the directional kernel interpretation. The original mask and observations remain in place. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open PqxdhRecordLiftInterface
variable {n : Nat}


variable {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Physical installation retains its exact guard, charge and complete projected World. -/
theorem word_beacon_install_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : KernelH) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((worldWorkH (fun current => pure (installBeaconKernelH owner shell kernel current))).run before) =
      (byteWorld (.inr (.installBeacon owner shell (.known (renderKernel crypto root kernel))))).run
        (projW crypto root before) := by
  have initial : (renderNative crypto root before.1.1).1.server.world.world.1 =
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (renderKernel crypto root) before.1.1.server.world.world := rfl
  have compared := congrArg (fun work => (fun result => (result.1,
    ((({(projW crypto root before).1.1.1 with server := {(projW crypto root before).1.1.1.server with
      world := {(projW crypto root before).1.1.1.server.world with
        world := (result.2, (projW crypto root before).1.1.1.server.world.world.2)}}},
        (projW crypto root before).1.1.2), (projW crypto root before).1.2), (projW crypto root before).2))) <$> work)
    (beacon_install_world (renderKernel crypto root) owner shell kernel before.1.1.server.world.world)
  simpa only [worldWorkH, nativeWorkH, StateT.run, simulateQ_map,
    simulateQ_pure, map_pure, Functor.map_map, byteWorld, Prod.map_def, id_eq,
    projW, renderWord, native_world_render, initial] using compared.symm


variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- Physical installation keeps its original final native mask and complete byte ambient poststate. -/
theorem ambient_beacon_install_render (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((beaconInstallKernelH owner shell kernel).run before) =
      (byteAmbient cfg (.inl (.world (.inr (.installBeacon owner shell (.known (renderKernel cfg.setup.source root kernel))))))).run (projW cfg.setup.source root before) := by
  have compared := congrArg (fun work => Prod.map id byteMask <$> work)
    (word_beacon_install_render cfg.setup.source root owner shell kernel before)
  have masked :
      Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((beaconInstallKernelH owner shell kernel).run before) =
        Prod.map id byteMask <$> (byteWorld (.inr (.installBeacon owner shell (.known (renderKernel cfg.setup.source root kernel))))).run (projW cfg.setup.source root before) := by
    simp only [beaconInstallKernelH, finishNativeH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
      word_mask_render, cells] at compared ⊢
    convert compared using 1
    rfl
  exact masked.trans (byte_world_ambient cfg _ _)

/-- Actual known installation preserves the prior root observations and reaches the original observed World source operation. -/
theorem observed_beacon_install_source (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((liftObservedH (beaconInstallKernelH owner shell kernel)).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld (.inr (.installBeacon owner shell (.known (renderKernel cfg.setup.source root kernel)))))).run
          (projectObserved cfg.setup.source root before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, simulateQ_spec_query]
  rw [observed_ambient_run]
  have compared := congrArg (fun work => (fun result =>
    (result.1, ((projectObserved cfg.setup.source root before).1, result.2))) <$> work)
    (ambient_beacon_install_render cfg root owner shell kernel before.2)
  simp only [lift_observed_run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    projectObserved] at compared ⊢
  convert compared using 1
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.word_beacon_install_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.word_beacon_install_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ambient_beacon_install_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ambient_beacon_install_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_beacon_install_source

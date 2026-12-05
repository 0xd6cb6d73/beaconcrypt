-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsWorldLift
/-! Full native and Word projection interprets installed kernels while retaining the actual source primitive updates, counters, root snapshots, provider and private root cache. Bare authentication effects retain their original final-mask timing. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- A World update changes only the actual source World inside the restored Native state. -/
theorem native_world_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : NativeH n source P) (after : WorldH n) :
    renderNative crypto value {before with server := {before.server with world := {before.server.world with world := after}}} =
      ({(renderNative crypto value before).1 with server := {(renderNative crypto value before).1.server with
        world := {(renderNative crypto value before).1.server.world with world :=
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto value) after,
            (renderNative crypto value before).1.server.world.world.2)}}}, (renderNative crypto value before).2) := rfl

/-- Classical auxiliary replacement commutes with full Native restoration. -/
theorem native_auxiliary_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : NativeH n source P) (after : RegistrationServerRoleBackend.State) :
    renderNative crypto value {before with server := {before.server with world := {before.server.world with auxiliary := after}}} =
      (RegistrationNativeKemServerInterface.withRole (renderNative crypto value before).1 after,
        (renderNative crypto value before).2) := rfl

/-- The source World lens retains the full native, provider, receipt and private root-cache suffix. -/
noncomputable def byteWorld (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    StateT (StateB n source P KemSK) ProbComp ((PqxdhRecordLiftInterface.EnvEffects n).Range query) := fun before =>
  (fun result => (result.1,
    ((({before.1.1.1 with server := {before.1.1.1.server with world := {before.1.1.1.server.world with
      world := (result.2, before.1.1.1.server.world.world.2)}}}, before.1.1.2), before.1.2), before.2))) <$>
    (PqxdhRecordLiftWorld.effects query).run before.1.1.1.server.world.world.1

/-- The bare original coin lens keeps full Word state and the original uniform and effect charges. -/
theorem word_coin_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (coin : unifSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((worldWorkH (effectsH (.inl coin))).run before) =
      (byteWorld (.inl coin)).run (projW crypto value before) := by
  have initial : (renderNative crypto value before.1.1).1.server.world.world.1 =
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (renderKernel crypto value) before.1.1.server.world.world := rfl
  have compared := congrArg (fun work => (fun result => (result.1,
    ((({(projW crypto value before).1.1.1 with server := {(projW crypto value before).1.1.1.server with
      world := {(projW crypto value before).1.1.1.server.world with
        world := (result.2, (projW crypto value before).1.1.1.server.world.world.2)}}},
        (projW crypto value before).1.1.2), (projW crypto value before).1.2), (projW crypto value before).2))) <$> work)
    (coin_render crypto value coin before.1.1.server.world.world)
  simpa only [worldWorkH, nativeWorkH, StateT.run, simulateQ_map, Functor.map_map,
    byteWorld, Prod.map_def, id_eq, projW, renderWord, native_world_render, initial] using compared

/-- The bare original hash lens keeps full Word state, the complete hash cache and original counted draws. -/
theorem word_hash_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (bytes : Pqxdh.Bytes) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((worldWorkH (effectsH (.inr (.hash bytes)))).run before) =
      (byteWorld (.inr (.hash bytes))).run (projW crypto value before) := by
  have initial : (renderNative crypto value before.1.1).1.server.world.world.1 =
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (renderKernel crypto value) before.1.1.server.world.world := rfl
  have compared := congrArg (fun work => (fun result => (result.1,
    ((({(projW crypto value before).1.1.1 with server := {(projW crypto value before).1.1.1.server with
      world := {(projW crypto value before).1.1.1.server.world with
        world := (result.2, (projW crypto value before).1.1.1.server.world.world.2)}}},
        (projW crypto value before).1.1.2), (projW crypto value before).1.2), (projW crypto value before).2))) <$> work)
    (hash_render crypto value bytes before.1.1.server.world.world)
  simpa only [worldWorkH, nativeWorkH, StateT.run, simulateQ_map, Functor.map_map,
    byteWorld, Prod.map_def, id_eq, projW, renderWord, native_world_render, initial] using compared

/-- The byte native boundary masks only its actual uniform coordinate. -/
noncomputable def byteMask (before : StateB n source P KemSK) : StateB n source P KemSK :=
  (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)

/-- The complete Word projection commutes with the original native mask. -/
theorem word_mask_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : StateH n source P KemSK) :
    projW crypto value ((maskNativeH before.1.1, before.1.2), before.2) =
      byteMask (projW crypto value before) := by
  simp only [projW, renderWord, render_maskNativeH, byteMask]

/-- The original masked coin callback preserves full source state and the exact source mask timing. -/
theorem masked_coin_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (coin : unifSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((finishNativeH (worldWorkH (effectsH (.inl coin)))).run before) =
      Prod.map id byteMask <$> (byteWorld (.inl coin)).run (projW crypto value before) := by
  have compared := congrArg (fun work => Prod.map id byteMask <$> work)
    (word_coin_render crypto value coin before)
  simpa only [finishNativeH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    word_mask_render] using compared

/-- The original masked hash callback preserves cache and full source state before its final mask. -/
theorem masked_hash_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (bytes : Pqxdh.Bytes) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((finishNativeH (worldWorkH (effectsH (.inr (.hash bytes))))).run before) =
      Prod.map id byteMask <$> (byteWorld (.inr (.hash bytes))).run (projW crypto value before) := by
  have compared := congrArg (fun work => Prod.map id byteMask <$> work)
    (word_hash_render crypto value bytes before)
  simpa only [finishNativeH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    word_mask_render] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_world_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_world_render
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_auxiliary_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_auxiliary_render
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_coin_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_coin_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_hash_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_hash_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteMask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_mask_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_mask_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.masked_coin_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.masked_coin_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.masked_hash_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.masked_hash_render

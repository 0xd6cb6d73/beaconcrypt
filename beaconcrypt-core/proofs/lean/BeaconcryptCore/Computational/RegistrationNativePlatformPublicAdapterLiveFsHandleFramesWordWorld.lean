-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWorldSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsNativeSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsWordDispatch
/-! Full World source transport lifts through the actual native and Word lenses, preserving the provider, root receipts and pinned cache. Its final native mask is exactly the original ambient boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem word_world_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
        ((worldWorkH (effectsH query)).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorld query).run (projW crypto root before) := by
  have initial : (renderNative crypto root before.1.1).1.server.world.world.1 =
      nativeWorld crypto root before.1.1.server.world.world := rfl
  have compared := congrArg (fun work => (fun result => (result.1,
    ((({(projW crypto root before).1.1.1 with server := {(projW crypto root before).1.1.1.server with
      world := {(projW crypto root before).1.1.1.server.world with
        world := (result.2, (projW crypto root before).1.1.1.server.world.world.2)}}},
        (projW crypto root before).1.1.2), (projW crypto root before).1.2), (projW crypto root before).2))) <$> work)
    (effects_source crypto root query before.1.1.server.world.world)
  simpa only [worldWorkH, nativeWorkH, StateT.run, simulateQ_map, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorld, Prod.map_def, id_eq, projW, renderWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_world_render, initial, nativeWorld] using compared

theorem masked_world_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
        ((finishNativeH (worldWorkH (effectsH query))).run before) =
      Prod.map id RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteMask <$>
        (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteWorld query).run (projW crypto root before) := by
  have compared := congrArg (fun work => Prod.map id RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteMask <$> work)
    (word_world_source crypto root query before)
  simpa only [finishNativeH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_mask_render] using compared

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

theorem world_leaf_source (index : Nat) (root : RootOutput) (exposed : Bool)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((finishNativeH (worldWorkH (effectsH query))).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed
        (.inl (.inl (.world query)))).run (projW cfg.setup.source root before) :=
  (masked_world_source cfg.setup.source root query before).trans
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_world_ambient cfg query _).trans
      (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.source_word_ambient cfg index root exposed
        (.inl (.world query)) _).symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.word_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.word_world_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.masked_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.masked_world_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.world_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.world_leaf_source

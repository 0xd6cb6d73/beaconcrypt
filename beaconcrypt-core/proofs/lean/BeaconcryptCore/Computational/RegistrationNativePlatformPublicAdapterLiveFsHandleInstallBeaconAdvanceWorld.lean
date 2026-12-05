-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconEntryBody
/-! Physical Beacon phase advancement retains every original charged refusal and update under full World kernel interpretation. Abort uses this exact administrative source operation before the original mask. -/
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


/-- Advancing a physical owner retains every charged guard and full source World under arbitrary kernel interpretation. -/
theorem advance_owner_world (interpret : KernelH → ConcreteRatchetKernel) (service : QueryImpl CellSpec ProbComp)
    (owner : Nat) (target : InactivePhase) (before : WorldH n) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret) <$>
      simulateQ service ((effectsH (.inr (.advanceOwner owner target))).run before) =
      (PqxdhRecordLiftWorld.effects (.inr (.advanceOwner owner target))).run
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret before) := by
  cases found : before.owners[owner]? with
  | none =>
      simp [effectsH, capabilityH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, StateT.run,
        chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found]
  | some phase =>
      cases phase with
      | inactive previous =>
          by_cases allowed : PqxdhRecordLiftWorld.LegalAdvance previous target
          all_goals
            simp [effectsH, capabilityH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, StateT.run,
              chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind,
              RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found,
              RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase, allowed, List.map_set]
      | established shell kernel =>
          simp [effectsH, capabilityH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, StateT.run,
            chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind,
            RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native, found,
            RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase]

variable {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Physical owner advancement keeps the complete projected Word state and its exact charged source outcome. -/
theorem word_advance_owner_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (owner : Nat) (target : InactivePhase) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((worldWorkH (effectsH (.inr (.advanceOwner owner target)))).run before) =
      (byteWorld (.inr (.advanceOwner owner target))).run (projW crypto value before) := by
  have initial : (renderNative crypto value before.1.1).1.server.world.world.1 =
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native
        (renderKernel crypto value) before.1.1.server.world.world := rfl
  have compared := congrArg (fun work => (fun result => (result.1,
    ((({(projW crypto value before).1.1.1 with server := {(projW crypto value before).1.1.1.server with
      world := {(projW crypto value before).1.1.1.server.world with
        world := (result.2, (projW crypto value before).1.1.1.server.world.world.2)}}},
        (projW crypto value before).1.1.2), (projW crypto value before).1.2), (projW crypto value before).2))) <$> work)
    (advance_owner_world (renderKernel crypto value)
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
      owner target before.1.1.server.world.world)
  simpa only [worldWorkH, nativeWorkH, StateT.run, simulateQ_map, Functor.map_map,
    byteWorld, Prod.map_def, id_eq, projW, renderWord, native_world_render, initial] using compared


variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- Physical owner advancement keeps its original final native mask and complete byte ambient poststate. -/
theorem ambient_advance_owner_render (owner : Nat) (target : InactivePhase) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((finishNativeH (worldWorkH (effectsH (.inr (.advanceOwner owner target))))).run before) =
      (byteAmbient cfg (.inl (.world (.inr (.advanceOwner owner target))))).run (projW cfg.setup.source root before) := by
  have compared := congrArg (fun work => Prod.map id byteMask <$> work)
    (word_advance_owner_render cfg.setup.source root owner target before)
  have masked :
      Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((finishNativeH (worldWorkH (effectsH (.inr (.advanceOwner owner target))))).run before) =
        Prod.map id byteMask <$> (byteWorld (.inr (.advanceOwner owner target))).run (projW cfg.setup.source root before) := by
    simpa only [finishNativeH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
      word_mask_render, cells] using compared
  exact masked.trans (byte_world_ambient cfg _ _)

/-- Actual abort-phase advancement preserves the prior root observations and reaches the original observed World source operation. -/
theorem observed_advance_owner_source (owner : Nat) (target : InactivePhase)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((liftObservedH (finishNativeH (worldWorkH (effectsH (.inr (.advanceOwner owner target)))))).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld (.inr (.advanceOwner owner target)))).run
          (projectObserved cfg.setup.source root before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, simulateQ_spec_query]
  rw [observed_ambient_run]
  have compared := congrArg (fun work => (fun result =>
    (result.1, ((projectObserved cfg.setup.source root before).1, result.2))) <$> work)
    (ambient_advance_owner_render cfg root owner target before.2)
  simp only [lift_observed_run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    projectObserved] at compared ⊢
  convert compared using 1
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.advance_owner_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.advance_owner_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.word_advance_owner_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.word_advance_owner_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ambient_advance_owner_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ambient_advance_owner_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_advance_owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.observed_advance_owner_source

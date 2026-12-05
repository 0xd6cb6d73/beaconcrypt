-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRootLift
/-! Full World rendering retains the source primitive counters and hash cache while interpreting installed opaque kernels. Counted samplers use the identical original uniform computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat}

/-- Primitive replacement commutes with the complete installed-kernel interpretation. -/
theorem world_primitive_render (interpret : KernelH → ConcreteRatchetKernel)
    (before : WorldH n) (primitive : PqxdhRecordLiftWorld.Primitive) :
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret {before with primitive := primitive} =
      {RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret before with primitive := primitive} := rfl

/-- Charging the actual source effect retains every interpreted installed kernel. -/
theorem world_charge_render (interpret : KernelH → ConcreteRatchetKernel)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : WorldH n) :
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret (chargeKindH (PqxdhRecordLiftInterface.effectKind query) before) =
      PqxdhRecordLiftWorld.chargeEffect query (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native interpret before) := rfl

/-- Counted sampling forwards precisely the original source coins and preserves the full World projection. -/
theorem sampled_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) {Value : Type} (work : ProbComp Value) (before : WorldH n) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto value)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((sampledH work).run before) =
      (PqxdhRecordLiftWorld.sampled work).run (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto value) before) := by
  simp only [sampledH, StateT.run, bind_pure_comp, simulateQ_map,
    coins_eval, Functor.map_map, PqxdhRecordLiftWorld.sampled, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native]
  rfl

/-- Every original coin effect keeps its charge and exact counted draw under full World rendering. -/
theorem coin_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (coin : unifSpec.Domain) (before : WorldH n) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto value)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((effectsH (.inl coin)).run before) =
      (PqxdhRecordLiftWorld.effects (.inl coin)).run
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto value) before) := by
  exact sampled_render crypto value (unifSpec.query coin : ProbComp _)
      (chargeKindH (PqxdhRecordLiftInterface.effectKind (.inl coin)) before)

/-- The original hash effect preserves its complete cache, counted draws and charged World. -/
theorem hash_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (bytes : Pqxdh.Bytes) (before : WorldH n) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto value)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((effectsH (.inr (.hash bytes))).run before) =
      (PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto value) before) := by
  simp only [effectsH, capabilityH, sampledH, StateT.run, bind_pure_comp, simulateQ_map,
    coins_eval, Functor.map_map, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
    PqxdhRecordLiftWorld.sampled, chargeKindH, PqxdhRecordLiftWorld.chargeEffect,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.world_primitive_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.world_primitive_render
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.world_charge_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.world_charge_render
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sampled_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sampled_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.coin_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.coin_render
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.hash_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.hash_render

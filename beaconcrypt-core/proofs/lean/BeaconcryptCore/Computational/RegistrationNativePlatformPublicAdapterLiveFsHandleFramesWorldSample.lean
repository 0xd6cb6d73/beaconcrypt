-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-! Original counted World coins and administrative markers commute with the exact full kernel rendering. Legacy seed caches and every unrelated physical coordinate are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {n : Nat}

noncomputable def nativeWorld (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) :
    WorldH n → PqxdhRecordLiftWorld.State n :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native (renderKernel crypto root)

theorem unused_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : WorldH n) (role : Role) (ref : KernelRef n) :
    unusedH before role ref = decide (PqxdhRecordLiftWorld.Unused (nativeWorld crypto root before) role ref) := by
  cases ref <;> simp [unusedH, PqxdhRecordLiftWorld.Unused, nativeWorld,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native]

theorem mark_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : WorldH n) (role : Role) (ref : KernelRef n) :
    nativeWorld crypto root (markUsedH before role ref) =
      PqxdhRecordLiftWorld.markUsed (nativeWorld crypto root before) role ref := by
  cases ref <;> rfl

theorem charge_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (query : (EnvEffects n).Domain) (before : WorldH n) :
    nativeWorld crypto root (chargeKindH (effectKind query) before) =
      PqxdhRecordLiftWorld.chargeEffect query (nativeWorld crypto root before) := rfl

theorem sampled_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    {Value : Type} (work : ProbComp Value) (before : WorldH n) :
    Prod.map id (nativeWorld crypto root) <$>
      simulateQ (CellService.worldZero crypto root) ((sampledH work).run before) =
      (PqxdhRecordLiftWorld.sampled work).run (nativeWorld crypto root before) := by
  simp only [sampledH, PqxdhRecordLiftWorld.sampled, StateT.run, simulateQ_bind,
    coins_eval, simulateQ_pure, map_bind, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.nativeWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.nativeWorld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.unused_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.unused_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.mark_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.mark_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.charge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.charge_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.sampled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.sampled_source

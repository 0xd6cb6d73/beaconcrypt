-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsWorldSource
/-! Ordinary record work replaces only the actual reached World and platform. Complete Word projection retains roots, frontend owners, cache, provider, immutable receipts and every other native field. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (native)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E Reader Response : Type} {base : OracleSpec I}

def withRecordWorldH (before : NativeH n source P) (world : WorldH n) (platform : P) : NativeH n source P :=
  { before with server := {before.server with world := {before.server.world with world := world}}, platform := platform }

def withRecordWorldB (before : StateB n source P KemSK) (world : PqxdhRecordLiftWorld.State n) (platform : P) :
    StateB n source P KemSK :=
  ((({before.1.1.1 with server := {before.1.1.1.server with world :=
    {before.1.1.1.server.world with world := (world, before.1.1.1.server.world.world.2)}}}, platform), before.1.2), before.2)

theorem record_world_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before : StateH n source P KemSK) (world : WorldH n) (platform : P) :
    projW crypto root ((withRecordWorldH before.1.1 world platform, before.1.2), before.2) =
      withRecordWorldB (projW crypto root before) (native (renderKernel crypto root) world) platform := rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
variable (route : RawCtxServerRouting.SenderDecoder)

noncomputable def byteRecordWork (query : PqxdhRecordLiftInterface.RecordQuery) :
    StateT (StateB n source P KemSK) ProbComp ((PqxdhRecordLiftInterface.RecordSpec .O).Range query) := fun before =>
  (fun result => (result.1.1, withRecordWorldB before result.1.2 result.2)) <$>
    ((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run
      before.1.1.1.server.world.world.1).run before.1.1.2

theorem record_work_source (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ (CellService.worldZero setup.source root)
      ((recordWorkH setup codec reserve route query).run before) =
      (byteRecordWork setup codec reserve route query).run (projW setup.source root before) := by
  have compared := congrArg (fun work => (fun result =>
    (result.1.1, withRecordWorldB (projW setup.source root before) result.1.2 result.2)) <$> work)
    (guarded_record_source setup codec reserve root route query before.1.1.server.world.world before.1.1.platform)
  simp only [recordWorkH, nativeWorkH, StateT.run, simulateQ_map, Functor.map_map,
    Prod.map_def, id_eq, byteRecordWork] at compared ⊢
  convert compared using 1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.withRecordWorldH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.withRecordWorldH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.withRecordWorldB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.withRecordWorldB
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_world_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_world_render
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteRecordWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteRecordWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_work_source

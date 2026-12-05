-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsWorldEvaluate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsWorldNative
/-! The full actual ordinary record World reproduces its original byte source, including the original public length refusal before controller execution. The public cursor reads only source-preserved counters and identifiers. -/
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
variable {n : Nat} {P I KemSK E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
variable (route : RawCtxServerRouting.SenderDecoder)

theorem world_record_source (query : PqxdhRecordLiftInterface.RecordQuery) (before : WorldH n) (previous : P) :
    (fun result => ((result.1.1, native (renderKernel setup.source root) result.1.2), result.2)) <$>
      simulateQ (CellService.worldZero setup.source root)
        (((recordClientH setup codec reserve route query).run before).run previous) =
      ((RegistrationNativePlatformOrdinaryWorld.handler setup codec reserve route (.inr (.inr query))).run
        (native (renderKernel setup.source root) before)).run previous := by
  rw [world_record_evaluate]
  exact (world_record_native setup codec reserve root route query before previous).symm

theorem shell_source (before : WorldH n) :
    shellH before = CborRecordWorldCursor.worldShell (native (renderKernel setup.source root) before) := by
  dsimp only [shellH, CborRecordWorldCursor.worldShell]
  apply congrArg₂ CborRecordWorldClient.Shell.mk
  · cases found : before.server with
    | none => simp only [native, found, Option.map_none]
    | some server =>
      simp only [native, found, Option.map_some]
      congr 2
      funext key
      dsimp only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer,
        RawCtxGenericRoleStorage.nativeServer]
      cases peer : server.records.server.peers key <;> rfl
  · funext owner
    simp only [native, List.getElem?_map]
    cases found : before.owners[owner]? with
    | none => rfl
    | some phase => cases phase <;> rfl

theorem guarded_record_source (query : PqxdhRecordLiftInterface.RecordQuery) (before : WorldH n) (previous : P) :
    (fun result => ((result.1.1, native (renderKernel setup.source root) result.1.2), result.2)) <$>
      simulateQ (CellService.worldZero setup.source root)
        (((guardedRecordH setup codec reserve route query).run before).run previous) =
      ((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run
        (native (renderKernel setup.source root) before)).run previous := by
  dsimp only [guardedRecordH, RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run]
  rw [shell_source]
  cases refused : CborRecordWorldClient.refusal (.inr (.inr query))
    (CborRecordWorldCursor.worldShell (native (renderKernel setup.source root) before)) with
  | none => exact world_record_source setup codec reserve root route query before previous
  | some reply =>
    change (fun result => ((result.1.1, native (renderKernel setup.source root) result.1.2), result.2)) <$>
      simulateQ (CellService.worldZero setup.source root) (pure ((reply, before), previous)) =
      pure ((reply, native (renderKernel setup.source root) before), previous)
    simp only [simulateQ_pure, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.world_record_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.shell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.shell_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.guarded_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.guarded_record_source

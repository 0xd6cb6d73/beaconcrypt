-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsNativeWork
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform
/-! The source record boundary retains its original final native mask. The concrete ordinary World uniform law removes the Beacon getter's entrance mask without changing any operational field or platform outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E Reader Response : Type} {base : OracleSpec I}

def byteMask (before : StateB n source P KemSK) : StateB n source P KemSK :=
  (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)

theorem word_mask_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before : StateH n source P KemSK) :
    projW crypto root ((maskNativeH before.1.1, before.1.2), before.2) =
      byteMask (projW crypto root before) := rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
variable (route : RawCtxServerRouting.SenderDecoder)

theorem byte_record_work_mask_input (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateB n source P KemSK) :
    Prod.map id byteMask <$> (byteRecordWork setup codec reserve route query).run before =
      Prod.map id byteMask <$> (byteRecordWork setup codec reserve route query).run (byteMask before) := by
  have initial := RegistrationNativePlatformPublicAdapterArchivalOrdinaryUniform.guarded_input
    setup codec reserve route (.inr (.inr query)) before.1.1.1.server.world.world.1
  have joint := congrArg (fun work => (fun result =>
    (result.1.1, withRecordWorldB before result.1.2 result.2)) <$> work.run before.1.1.2) initial
  simp only [map_apply, Functor.map_map, byteRecordWork, StateT.run, byteMask,
    Prod.map_def, id_eq] at joint ⊢
  convert joint using 1 <;> rfl

theorem finish_record_work_source (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((finishNativeH (recordWorkH setup codec reserve route query)).run before) =
      Prod.map id byteMask <$> (byteRecordWork setup codec reserve route query).run (projW setup.source root before) := by
  have compared := congrArg (fun work => Prod.map id byteMask <$> work)
    (record_work_source setup codec reserve root route query before)
  simp only [finishNativeH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    word_mask_render] at compared ⊢
  exact compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteMask
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.word_mask_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.word_mask_render
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byte_record_work_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byte_record_work_mask_input
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.finish_record_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.finish_record_work_source

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordBeacon

/-! Original primitive/platform/frame computations embed in the complete native Word with exact reached-state commits. Pure and bind laws retain every original cell/coin computation and all remaining Word coordinates; no body-source or statelessness certificate is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A B : Type}
variable {I Reader Response E : Type} {base : OracleSpec I}

/-- The exact original changing primitive and platform/frame layers over the unchanged Cell/coin interface. -/
abbrev RecordPrimitiveM (P A : Type) := StateT PqxdhRecordLiftWorld.Primitive
  (StateT (P × Frames) (OracleComp (CellService.Spec + unifSpec))) A

/-- Commit only the actual returned primitive and platform values, retaining the complete supplied native Word/provider/history/root carrier. -/
def recordNativeCommit
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (primitive : PqxdhRecordLiftWorld.Primitive) (platform : P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let reached := replaceSourceRecord {before.1.1.server.world.world with primitive} before
  (({reached.1.1 with platform}, before.1.2), before.2)

/-- Committing the actual original views changes no field. -/
theorem record_native_commit_initial
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    recordNativeCommit before before.1.1.server.world.world.primitive before.1.1.platform = before := rfl

/-- The reached primitive is exactly the supplied actual result. -/
theorem record_native_commit_primitive
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (primitive : PqxdhRecordLiftWorld.Primitive) (platform : P) :
    (recordNativeCommit before primitive platform).1.1.server.world.world.primitive = primitive := rfl

/-- The reached platform is exactly the supplied actual result. -/
theorem record_native_commit_platform
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (primitive : PqxdhRecordLiftWorld.Primitive) (platform : P) :
    (recordNativeCommit before primitive platform).1.1.platform = platform := rfl

/-- Successive exact commits retain the same complete surrounding state and the latest actual primitive/platform. -/
theorem record_native_commit_compose
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (first second : PqxdhRecordLiftWorld.Primitive) (previous after : P) :
    recordNativeCommit (recordNativeCommit before first previous) second after =
      recordNativeCommit before second after := rfl

/-- Exact native embedding of original typed primitive work, retaining all returned frames and complete reached Word. This is operational state bookkeeping, without a source key, evaluator or additional query. -/
noncomputable def nativeRecordWork (work : RecordPrimitiveM P A) :
    StateT Frames (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK)) A := fun past before =>
  (fun result => ((result.1.1, result.2.2), recordNativeCommit before result.1.2 result.2.1)) <$>
    (work.run before.1.1.server.world.world.primitive).run (before.1.1.platform, past)

/-- Exact full run retains the original reply, reached primitive/platform/frame and all remaining complete native Word fields. -/
theorem native_record_work_run (work : RecordPrimitiveM P A) (past : Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeRecordWork work).run past).run before =
      (fun result => ((result.1.1, result.2.2), recordNativeCommit before result.1.2 result.2.1)) <$>
        (work.run before.1.1.server.world.world.primitive).run (before.1.1.platform, past) := rfl

/-- Pure original work is pure in the complete native Word, with no reset or mask. -/
theorem native_record_work_pure (value : A) :
    (nativeRecordWork (n := n) (source := source) (KemSK := KemSK) (pure value : RecordPrimitiveM P A)) = pure value := by
  funext past before
  change ((nativeRecordWork (pure value)).run past).run before =
    ((pure value : StateT Frames (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK)) A).run past).run before
  simp only [native_record_work_run, StateT.run_pure, map_pure, record_native_commit_initial]

/-- Binding original stateful work resumes from its SAME reached primitive/platform/frame and complete Word. No caller body or poststate equality is assumed. -/
theorem native_record_work_bind (work : RecordPrimitiveM P A) (next : A → RecordPrimitiveM P B) :
    nativeRecordWork (n := n) (source := source) (KemSK := KemSK) (work >>= next) =
      (nativeRecordWork work >>= fun value => nativeRecordWork (next value)) := by
  funext past before
  change ((nativeRecordWork (work >>= next)).run past).run before =
    ((nativeRecordWork work >>= fun value => nativeRecordWork (next value)).run past).run before
  simp only [native_record_work_run, StateT.run_bind, map_bind, bind_map_left]
  apply bind_congr
  intro actual
  simp only [record_native_commit_primitive, record_native_commit_platform, record_native_commit_compose]

/-- Every literal native backend query is exactly the embedding of its original primitive/platform/frame query, including all actual charges, writers and optional failures. -/
theorem native_backend_record_work
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (query : RawCtxMixedOwner.NativeSpec.Domain) :
    nativeBackend (n := n) (source := source) setup codec reserve query =
      nativeRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve query) := rfl

/-- Pure result mapping commutes with the exact full-state native embedding, without dropping reached state. -/
theorem native_record_work_map (f : A → B) (work : RecordPrimitiveM P A) :
    nativeRecordWork (n := n) (source := source) (KemSK := KemSK) (f <$> work) = f <$> nativeRecordWork work := by
  rw [map_eq_bind_pure_comp, native_record_work_bind]
  simp only [Function.comp_apply, native_record_work_pure, map_eq_bind_pure_comp]
  rfl

/-- Every adaptive original native-primitive program embeds exactly into the closed actual native backend, retaining all changing states and original Cell/coin work. There is no caller query, body, source or frame certificate. -/
theorem native_backend_record_program
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (work : OracleComp RawCtxMixedOwner.NativeSpec A) :
    simulateQ (nativeBackend (n := n) (source := source) setup codec reserve) work =
      nativeRecordWork (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH
        setup codec reserve) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, native_record_work_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, native_record_work_bind, ← native_backend_record_work]
      exact bind_congr ih

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordPrimitiveM' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordPrimitiveM
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeCommit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeCommit
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_initial
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_primitive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_platform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_native_commit_compose
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeRecordWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeRecordWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_record_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_record_work
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_record_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_record_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeCommit includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceSourceRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeRecordWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeCommit]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_pure includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeRecordWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_bind includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeRecordWork,
  bind_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_bind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_record_work includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_record_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_record_work_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeRecordWork excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH]

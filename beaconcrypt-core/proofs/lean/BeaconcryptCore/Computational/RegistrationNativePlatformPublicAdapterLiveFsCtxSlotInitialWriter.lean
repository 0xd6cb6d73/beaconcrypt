-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialInv

/-! The actual writer callback and its entered-callback Boolean retain the same original probabilistic work, Rust result and reached P. The complete Word commit and original post-write marker are explicit for every source request outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- An entered actual writer retains its full reached P and appends the original write marker after every returned outcome. -/
noncomputable def wordWriter
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) : ServiceM n source P KemSK (RustM (core.option.Option (Slice U8))) := do
  let reply ← platformWork (writer request)
  recordKind .write false
  pure reply

/-- The local writer result commits actual P over the reached Word and emits a marker exactly when the callback was entered. -/
def finishWriter {A : Type} (result : A × (P × Bool)) (before : State n source P KemSK) : A × State n source P KemSK :=
  let committed := commitPlatform result.2.1 before
  (result.1, if result.2.2 then recordKindState .write false committed else committed)

private theorem writer_platform_run {A : Type} (work : StateT P ProbComp A) (before : State n source P KemSK) :
    (platformWork work).run before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

private theorem writer_kind_run (before : State n source P KemSK) :
    (recordKind .write false).run before = pure ((), recordKindState .write false before) := rfl

private theorem word_writer_run
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK) :
    (wordWriter writer request).run before =
      (fun result => (result.1, recordKindState .write false (commitPlatform result.2 before))) <$>
        simulateQ ctxQueries (simulateQ Known.coin ((writer request).run before.1.1.platform)) := by
  simp only [wordWriter, StateT.run_bind, writer_platform_run, bind_pure_comp,
    StateT.run_map, writer_kind_run, map_pure, Functor.map_map]

/-- The exact original one-writer source continuation derives Boolean-to-marker correspondence internally, including request failure and divergence. -/
theorem from_write_run
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (before : State n source P KemSK) :
    (RegistrationNativePlatformServerRecord.fromWrite (wordWriter writer) pending).run before =
      (fun result => finishWriter result before) <$>
        simulateQ ctxQueries (simulateQ Known.coin
          ((RegistrationNativePlatformServerRecord.fromWrite (platformWriter writer) pending).run
            (before.1.1.platform, false))) := by
  cases requested : pending.request with
  | fail error =>
      simp only [RegistrationNativePlatformServerRecord.fromWrite, requested,
        RegistrationNativePlatformServerRecord.continueWith, StateT.run_pure,
        simulateQ_pure, map_pure, finishWriter, commitPlatform, Bool.false_eq_true, ite_false]
  | div =>
      simp only [RegistrationNativePlatformServerRecord.fromWrite, requested,
        RegistrationNativePlatformServerRecord.continueWith, StateT.run_pure,
        simulateQ_pure, map_pure, finishWriter, commitPlatform, Bool.false_eq_true, ite_false]
  | ok request =>
      simp only [RegistrationNativePlatformServerRecord.fromWrite, requested,
        RegistrationNativePlatformServerRecord.continueWith, bind_pure_comp]
      rw [StateT.run_map, word_writer_run, StateT.run_map]
      simp only [platformWriter, StateT.run, simulateQ_map, Functor.map_map,
        finishWriter, ite_true]

/-- The returned CTX record enters exactly the original writer continuation; representation refusal bypasses the writer and preserves its actual P. -/
theorem from_record_run
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (record : CtxRomRecord) (before : State n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (wordWriter writer) pending record).run before =
      (fun result => finishWriter result before) <$>
        simulateQ ctxQueries (simulateQ Known.coin
          ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (platformWriter writer) pending record).run
            (before.1.1.platform, false))) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases converted : RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none =>
      simp only [StateT.run_pure, simulateQ_pure, map_pure, finishWriter, commitPlatform,
        Bool.false_eq_true, ite_false]
  | some pair => exact from_write_run writer _ before

/-- Opaque advanced-kernel restoration is a pure result map over the same actual writer, complete P and complete reached Word. -/
theorem record_program_run {K : Type}
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (record : CtxRomRecord) (before : State n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (wordWriter writer) value record).run before =
      (fun result => finishWriter result before) <$>
        simulateQ ctxQueries (simulateQ Known.coin
          ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (platformWriter writer) value record).run
            (before.1.1.platform, false))) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
  rw [StateT.run_map, from_record_run, StateT.run_map]
  simp only [simulateQ_map, Functor.map_map, finishWriter]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finishWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finishWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_write_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_write_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_record_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_record_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_program_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordWriter includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_program_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_record_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.finishWriter excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialWriterSource

/-! The actual initial writer and consumed-record suffix use only the original ambient coin work. Their component interpretation retains the complete reached platform, original post-write marker, every Rust/optional outcome and all CTX coordinates without a body, source or poststate premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem writer_platform_run {A : Type} (work : StateT P ProbComp A) (before : State n source P KemSK) :
    (platformWork work).run before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

private theorem writer_kind_run (before : State n source P KemSK) :
    (recordKind .write false).run before = pure ((), recordKindState .write false before) := rfl

private theorem writer_run
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK) :
    (wordWriter writer request).run before =
      (fun result => (result.1, recordKindState .write false (commitPlatform result.2 before))) <$>
        simulateQ ctxQueries (simulateQ Known.coin ((writer request).run before.1.1.platform)) := by
  simp only [wordWriter, StateT.run_bind, writer_platform_run, bind_pure_comp,
    StateT.run_map, writer_kind_run, map_pure, Functor.map_map]

private theorem writer_interpretation
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((wordWriter writer request).run before))).run ctx =
    (simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((wordWriter writer request).run before))).run ctx := by
  rw [writer_run]
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map]
  rw [Component.coin_program_source, Known.coin_program_source]

/-- In component mode the original writer retains its actual reply, full Word and all CTX histories, without any caller body or poststate condition. -/
theorem initial_writer_source (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal) ((wordWriter writer request).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((nativeWriter writer request).run (projectState key ctx.2.cache before)) := by
  rw [writer_interpretation]
  exact Initial.word_writer_source true decode ctxCrypto key kdf world stop direction ordinal writer request before ctx

/-- The literal original one-writer continuation transports every request/Rust outcome and complete reached source state in component mode. -/
theorem initial_from_write_source (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((RegistrationNativePlatformServerRecord.fromWrite (wordWriter writer) pending).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((RegistrationNativePlatformServerRecord.fromWrite (nativeWriter writer) pending).run
            (projectState key ctx.2.cache before)) := by
  cases requested : pending.request with
  | fail error =>
      simp only [RegistrationNativePlatformServerRecord.fromWrite, requested,
        RegistrationNativePlatformServerRecord.continueWith, StateT.run_pure, simulateQ_pure, map_pure]
  | div =>
      simp only [RegistrationNativePlatformServerRecord.fromWrite, requested,
        RegistrationNativePlatformServerRecord.continueWith, StateT.run_pure, simulateQ_pure, map_pure]
  | ok request =>
      simp only [RegistrationNativePlatformServerRecord.fromWrite, requested,
        RegistrationNativePlatformServerRecord.continueWith, bind_pure_comp, StateT.run_map,
        simulateQ_map]
      have compared := initial_writer_source decode ctxCrypto key kdf world stop direction ordinal
        writer request before ctx
      have lifted := congrArg (fun work => (fun result =>
        (((do let reply ← result.1.1; pending.resume reply), result.1.2), result.2)) <$> work) compared
      simpa only [Functor.map_map] using lifted

/-- Consuming any actual returned CTX record preserves its original representation-refusal branch and the same complete native writer/source computation. -/
theorem initial_from_record_source (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (record : CtxRomRecord) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (wordWriter writer) pending record).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (nativeWriter writer) pending record).run
            (projectState key ctx.2.cache before)) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases converted : RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none => simp only [StateT.run_pure, simulateQ_pure, map_pure]
  | some pair => exact initial_from_write_source decode ctxCrypto key kdf world stop direction ordinal writer _ before ctx

/-- Consumed material and advanced-kernel interpretation recover the literal original native pending writer while preserving every full reached state. -/
theorem initial_record_native_source {K : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (record : CtxRomRecord) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result =>
      ((RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse interpret) result.1.1,
        projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (wordWriter writer) value record).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (nativeWriter writer)
            (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value) record).run
              (projectState key ctx.2.cache before)) := by
  have compared := initial_from_record_source decode ctxCrypto key kdf world stop direction ordinal writer
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value) record before ctx
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source
    (wordWriter writer) interpret key value record, StateT.run_map, simulateQ_map, simulateQ_map,
    StateT.run_map] at compared
  simpa only [Functor.map_map] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_writer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_writer_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_from_write_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_from_write_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_from_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_from_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_record_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_record_native_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_writer_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_writer_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_from_write_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_writer_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_record_native_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_from_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_writer_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched]

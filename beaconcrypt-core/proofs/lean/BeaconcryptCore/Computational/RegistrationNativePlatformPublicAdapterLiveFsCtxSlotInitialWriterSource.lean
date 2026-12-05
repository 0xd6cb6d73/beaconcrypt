-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialPrepare

/-! The original writer and its post-write marker preserve the complete reached source state. Its actual probability work leaves every CTX history and cache coordinate unchanged, so consumed-record continuation transport needs no caller source or poststate condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal original writer callback commits actual platform work and then emits its original write marker on every returned Rust outcome. -/
noncomputable def nativeWriter
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.option.Option (Slice U8))) := do
  let reply ← RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (writer request)
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH .write false
  pure reply

private def nativeWritten (platform : P)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  (({before.1.1 with platform := platform, server := {before.1.1.server with world := {before.1.1.server.world with
      recordRequests := before.1.1.server.world.recordRequests ++ [.write]}}}, before.1.2), before.2)

private theorem writer_state_source (key : CtxKey) (cache : CtxRO.QueryCache) (platform : P)
    (before : State n source P KemSK) :
    projectState key cache (recordKindState .write false (commitPlatform platform before)) =
      nativeWritten platform (projectState key cache before) := rfl

private theorem slot_platform_run {A : Type} (work : StateT P ProbComp A) (before : State n source P KemSK) :
    (platformWork work).run before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

private theorem slot_kind_run (before : State n source P KemSK) :
    (recordKind .write false).run before = pure ((), recordKindState .write false before) := rfl

private theorem slot_writer_run
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK) :
    (wordWriter writer request).run before =
      (fun result => (result.1, recordKindState .write false (commitPlatform result.2 before))) <$>
        simulateQ ctxQueries (simulateQ Known.coin ((writer request).run before.1.1.platform)) := by
  simp only [wordWriter, StateT.run_bind, slot_platform_run, bind_pure_comp,
    StateT.run_map, slot_kind_run, map_pure, Functor.map_map]

private theorem native_platform_run {A : Type} (work : StateT P ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work).run before =
      (fun result => (result.1, (({before.1.1 with platform := result.2}, before.1.2), before.2))) <$>
        simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins (work.run before.1.1.platform) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, Functor.map_map]

private theorem native_kind_run
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH .write false).run before =
      pure ((), nativeWritten before.1.1.platform before) := rfl

private theorem native_writer_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    simulateQ (CellService.impl kdf world stop + CellService.coins) ((nativeWriter writer request).run before) =
      (fun result => (result.1, nativeWritten result.2 before)) <$> ((writer request).run before.1.1.platform) := by
  simp only [nativeWriter, StateT.run_bind, native_platform_run, bind_pure_comp,
    StateT.run_map, native_kind_run, map_pure, Functor.map_map, simulateQ_map, original_coins_source]
  rfl

/-- In either CTX mode the original writer retains its actual reply, full Word and all CTX histories, without any caller body or poststate condition. -/
theorem word_writer_source (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal) ((wordWriter writer request).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((nativeWriter writer request).run (projectState key ctx.2.cache before)) := by
  rw [slot_writer_run]
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map]
  rw [Known.coin_program_source, native_writer_run]
  simp only [Functor.map_map, writer_state_source]
  rfl

/-- The literal original one-writer continuation transports every request/Rust outcome and complete reached source state in either CTX mode. -/
theorem from_write_source (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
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
      have compared := word_writer_source real decode ctxCrypto key kdf world stop direction ordinal
        writer request before ctx
      have lifted := congrArg (fun work => (fun result =>
        (((do let reply ← result.1.1; pending.resume reply), result.1.2), result.2)) <$> work) compared
      simpa only [Functor.map_map] using lifted

/-- Consuming any actual returned CTX record preserves its original representation-refusal branch and the same complete native writer/source computation. -/
theorem from_record_source (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (record : CtxRomRecord) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (wordWriter writer) pending record).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (nativeWriter writer) pending record).run
            (projectState key ctx.2.cache before)) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases converted : RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none => simp only [StateT.run_pure, simulateQ_pure, map_pure]
  | some pair => exact from_write_source real decode ctxCrypto key kdf world stop direction ordinal writer _ before ctx

/-- Consumed material and advanced-kernel interpretation recover the literal original native pending writer while preserving every full reached state. -/
theorem record_native_source {K : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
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
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (wordWriter writer) value record).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (nativeWriter writer)
            (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value) record).run
              (projectState key ctx.2.cache before)) := by
  have compared := from_record_source real decode ctxCrypto key kdf world stop direction ordinal writer
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value) record before ctx
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source
    (wordWriter writer) interpret key value record, StateT.run_map, simulateQ_map, simulateQ_map,
    StateT.run_map] at compared
  simpa only [Functor.map_map] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativeWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativeWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_writer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_writer_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_write_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_write_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_native_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativeWriter includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_writer_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_native_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.from_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativeWriter excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

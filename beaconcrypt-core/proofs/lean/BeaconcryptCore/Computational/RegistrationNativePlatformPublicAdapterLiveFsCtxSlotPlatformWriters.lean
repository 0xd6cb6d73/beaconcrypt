-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPlatformProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialWriterSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuildPublish

/-! Original extracted response encoding and record helper callbacks retain their full reached platform and Word state on all Rust/optional outcomes. The response encoder adds no record marker; record writing retains its original postreply marker. Callback ASTs are instantiated internally from the actual source definitions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual extracted response writer executes its original platform AST with no additional marker. -/
noncomputable def encodeResponse
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) : ServiceM n source P KemSK
      (RustM (core.option.Option (alloc.vec.Vec U8))) :=
  RegistrationNativePlatformSourceCompletion.encodeWith (fun query => platformWork (writer query)) view

/-- Actual response encoding preserves every original outcome, full reached Word and entire CTX state in both modes. -/
theorem encode_response_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((encodeResponse writer view).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer view).run
          (projectState key ctx.2.cache before)) := by
  exact platform_program_source real decode ctxCrypto key crypto world stop direction ordinal writer
    (AdapterRegistrationWriterRequestExtraction.encodeResponse
      (E := E) (m := AdapterRegistrationWriterRequestMonad.Program E)
      (RegistrationNativePlatformWriter.responsePacket view)).run before ctx

/-- Actual response encoding derives full supported post-prefix facts from its internally supplied original AST. -/
theorem encode_response_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (RustM (core.option.Option (alloc.vec.Vec U8)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((encodeResponse writer view).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  exact platform_program_prefix real decode ctxCrypto key crypto world stop direction ordinal writer
    (AdapterRegistrationWriterRequestExtraction.encodeResponse
      (E := E) (m := AdapterRegistrationWriterRequestMonad.Program E)
      (RegistrationNativePlatformWriter.responsePacket view)).run before ctx held result supported

/-- The actual record helper retains its complete reached platform before the original postreply write marker. -/
noncomputable def writeRecord
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) : ServiceM n source P KemSK
      (RustM (core.option.Option (Slice U8))) :=
  Initial.wordWriter (RegistrationNativePlatformSourceCompletion.writeWith helper) request

private theorem native_write_with
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) :
    RegistrationNativePlatformSourceCompletion.writeWith
      (fun query => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (helper query)) request =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH
        (RegistrationNativePlatformSourceCompletion.writeWith helper request) :
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
            (n := n) (source := source) (P := P) (KemSK := KemSK) _) := by
  simpa only [RegistrationNativePlatformSourceCompletion.writeWith, simulateQ_map] using
    (native_platform_program (n := n) (source := source) (KemSK := KemSK) helper
      (AdapterRecordNativeWriter.borrow <$>
        (AdapterRecordHelperRouting.route
          (E := E) (m := AdapterRecordHelperRequestMonad.Program E) request).run))

/-- The private-payload writer suffix is literally the actual original helper AST followed by its same postreply marker. -/
theorem native_writer_actual
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) :
    (Initial.nativeWriter (RegistrationNativePlatformSourceCompletion.writeWith helper) request :
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK) _) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH helper request := by
  unfold Initial.nativeWriter RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH
  rw [native_write_with]

/-- The actual record helper keeps all original outcomes, reached platform and post-write marker in both modes. -/
theorem write_record_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((writeRecord helper request).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH helper request).run
          (projectState key ctx.2.cache before)) := by
  rw [writeRecord, ← native_writer_actual]
  exact Initial.word_writer_source real decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformSourceCompletion.writeWith helper) request before ctx

private theorem writers_platform_run {A : Type} (work : StateT P ProbComp A) (before : State n source P KemSK) :
    (platformWork work).run before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

private theorem writers_kind_run (before : State n source P KemSK) :
    (recordKind .write false).run before = pure ((), recordKindState .write false before) := rfl

private theorem write_record_run
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK) :
    (writeRecord helper request).run before =
      (fun result => (result.1, recordKindState .write false (commitPlatform result.2 before))) <$>
        simulateQ ctxQueries (simulateQ Known.coin
          ((RegistrationNativePlatformSourceCompletion.writeWith helper request).run before.1.1.platform)) := by
  simp only [writeRecord, Initial.wordWriter, StateT.run_bind, writers_platform_run, bind_pure_comp,
    StateT.run_map, writers_kind_run, map_pure, Functor.map_map]

private theorem writers_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- Every actual record helper outcome derives the full post-prefix, including the original postreply marker. -/
theorem write_record_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (RustM (core.option.Option (Slice U8)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((writeRecord helper request).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [write_record_run] at supported
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map] at supported
  rw [Known.coin_program_source] at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact record_kind_prefix real decode ctxCrypto key crypto world stop direction ordinal .write false
    (commitPlatform raw.2 before) ctx (commit_platform_prefix key ctx raw.2 before held)
    (((), recordKindState .write false (commitPlatform raw.2 before)), ctx)
    (by simp only [recordKind, StateT.run, simulateQ_pure, writers_pure_apply,
      support_pure, Set.mem_singleton_iff])

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encodeResponse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encodeResponse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encode_response_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encode_response_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encode_response_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encode_response_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.writeRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.writeRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_writer_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_writer_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.write_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.write_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.write_record_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.write_record_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encode_response_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program_source,
  BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestExtraction.encodeResponse]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encodeResponse excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.write_record_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_writer_actual,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_writer_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_platform_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.write_record_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_kind_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

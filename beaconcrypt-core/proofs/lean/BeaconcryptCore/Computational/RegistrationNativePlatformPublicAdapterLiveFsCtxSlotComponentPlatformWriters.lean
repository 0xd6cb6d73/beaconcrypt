-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialPrepareSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPlatformWriters

/-! Actual response encoders and record helpers instantiate their original extracted platform ASTs internally under component interpretation. Full adaptive returned P, all Rust/optional results, original writer postreply markers and every Word/CTX coordinate remain. No mask, World charge, source/body or poststate certificate is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A : Type}

/-- Every actual adaptive platform AST preserves the full original Word and entire unchanged CTX state in component mode. -/
theorem platform_program_source {J : Type} {spec : OracleSpec J}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (fun query => platformWork (implementation query)) work).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (fun query => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH
          (implementation query)) work).run (projectState key ctx.2.cache before)) := by
  rw [platform_program, native_platform_program]
  exact Component.platform_work_source decode ctxCrypto key crypto world stop direction ordinal
    (simulateQ implementation work) before ctx

/-- Actual adaptive platform callback support derives its complete post-prefix with no caller postcondition. -/
theorem platform_program_prefix {J : Type} {spec : OracleSpec J}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (fun query => platformWork (implementation query)) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  exact platform_work_prefix decode ctxCrypto key crypto world stop direction ordinal
    (simulateQ implementation work) before ctx held result
    (by simpa only [platform_program] using supported)
/-- Actual response encoding preserves every original outcome, full reached Word and entire CTX state in component mode. -/
theorem encode_response_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((encodeResponse writer view).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer view).run
          (projectState key ctx.2.cache before)) := by
  exact platform_program_source decode ctxCrypto key crypto world stop direction ordinal writer
    (AdapterRegistrationWriterRequestExtraction.encodeResponse
      (E := E) (m := AdapterRegistrationWriterRequestMonad.Program E)
      (RegistrationNativePlatformWriter.responsePacket view)).run before ctx

/-- Actual response encoding derives full supported post-prefix facts from its internally supplied original AST. -/
theorem encode_response_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (RustM (core.option.Option (alloc.vec.Vec U8)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((encodeResponse writer view).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  exact platform_program_prefix decode ctxCrypto key crypto world stop direction ordinal writer
    (AdapterRegistrationWriterRequestExtraction.encodeResponse
      (E := E) (m := AdapterRegistrationWriterRequestMonad.Program E)
      (RegistrationNativePlatformWriter.responsePacket view)).run before ctx held result supported

/-- The actual record helper keeps all original outcomes, reached platform and post-write marker in component mode. -/
theorem write_record_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((writeRecord helper request).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH helper request).run
          (projectState key ctx.2.cache before)) := by
  rw [writeRecord, ← native_writer_actual]
  exact initial_writer_source decode ctxCrypto key crypto world stop direction ordinal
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
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (RustM (core.option.Option (Slice U8)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((writeRecord helper request).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [write_record_run] at supported
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map] at supported
  rw [Component.coin_program_source] at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact Component.record_kind_prefix decode ctxCrypto key crypto world stop direction ordinal .write false
    (commitPlatform raw.2 before) ctx (commit_platform_prefix key ctx raw.2 before held)
    (((), recordKindState .write false (commitPlatform raw.2 before)), ctx)
    (by simp only [recordKind, StateT.run, simulateQ_pure, writers_pure_apply,
      support_pure, Set.mem_singleton_iff])

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.write_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.write_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.write_record_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.write_record_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_platform_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.write_record_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_writer_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_writer_actual]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.write_record_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_kind_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_program_source,
  BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestExtraction.encodeResponse]

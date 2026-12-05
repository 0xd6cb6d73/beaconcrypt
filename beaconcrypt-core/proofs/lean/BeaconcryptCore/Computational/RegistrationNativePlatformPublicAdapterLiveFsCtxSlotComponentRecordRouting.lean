-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordGuard

/-! The complete ordinary record boundary retains the original public frame-size refusal, public-to-physical Beacon routing and current-only native masks. All original actual callback effects and historical fields remain; no runtime material/source evaluator or extra query is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- The exact native full-World/P embedding of the literal guarded operation is the original recordWorkH, retaining the same actual reached state and every optional outcome. -/
theorem native_guarded_record_actual
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery) :
    nativeWorldRecordWork (n := n) (source := source)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.guardedRecordH setup codec reserve route query) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH setup codec reserve route query := by
  funext before
  change (nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.guardedRecordH
    setup codec reserve route query)).run before =
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH setup codec reserve route query).run before)
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, Functor.map_map]
  rfl

/-- Literal public record routing preserves the original current-only mask, public Beacon lookup and same physical World owner selection. Missing public owners retain their original pure reply after Get's mask. -/
noncomputable def recordQueries
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (ServiceM n source P KemSK)
  | .inl query => Component.finishNative (guardedRecordWord reserve route decode (.inl query))
  | .inr (owner, .inl plain) => do
      let before ← getNative
      match before.beacons[owner]? with
      | none => pure none
      | some selected =>
          Component.finishNative (guardedRecordWord reserve route decode
            (.inr (selected.worldOwner, .inl plain)))
  | .inr (owner, .inr raw) => do
      let before ← getNative
      match before.beacons[owner]? with
      | none => pure .None
      | some selected =>
          Component.finishNative (guardedRecordWord reserve route decode
            (.inr (selected.worldOwner, .inr raw)))


private def recordMask (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def sourceRecordMask
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

private theorem record_mask_source (key : CtxRomAuth.CtxKey) (cache : CtxRomAuth.CtxRO.QueryCache)
    (before : State n source P KemSK) :
    projectState key cache (recordMask before) = sourceRecordMask (projectState key cache before) := rfl

private theorem record_finish_run (work : ServiceM n source P KemSK A) (before : State n source P KemSK) :
    (Component.finishNative work).run before =
      (fun result => (result.1, recordMask result.2)) <$> work.run before := rfl

private theorem source_record_finish_run
    (work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH work).run before =
      (fun result => (result.1, sourceRecordMask result.2)) <$> work.run before := rfl

/-- The actual guarded physical operation restores the complete original native reply/Word through exactly the original post-callback current-only mask, with no caller body or poststate certificate. -/
theorem masked_record_work_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((Component.finishNative (guardedRecordWord reserve route codec.frameRead query)).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH setup codec reserve route query)).run
            (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [record_finish_run, source_record_finish_run]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, record_mask_source]
  have law := guarded_record_word_source setup codec reserve world stop direction ordinal route query before ctx held
  dsimp only at law
  rw [native_guarded_record_actual] at law
  simpa only [Functor.map_map] using congrArg
    (fun work => (fun result => (result.1, sourceRecordMask result.2)) <$> work) law

/-- Actual post-callback masking preserves full changing CTX Prefix from the SAME guarded operation support, retaining every old receipt/provider/root and all other current counter fields. -/
theorem masked_record_work_prefix
    (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.finishNative (guardedRecordWord reserve route decode query)).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [record_finish_run] at supported
  simp only [simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact BuildPreservation.mask_word_prefix key actual.2 actual.1.2
    (guarded_record_word_prefix crypto key kdf world stop direction ordinal reserve route decode query before ctx held actual reached)


private theorem native_record_get_run
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH.run before =
      pure (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, sourceRecordMask before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, map_pure]
  rfl

private theorem record_queries_run
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    (recordQueries reserve route decode query).run before =
      (match query with
      | .inl operation => (Component.finishNative (guardedRecordWord reserve route decode (.inl operation))).run before
      | .inr (owner, .inl plain) => match before.1.1.beacons[owner]? with
          | none => pure (none, recordMask before)
          | some selected => (Component.finishNative
              (guardedRecordWord reserve route decode (.inr (selected.worldOwner, .inl plain)))).run (recordMask before)
      | .inr (owner, .inr raw) => match before.1.1.beacons[owner]? with
          | none => pure (.None, recordMask before)
          | some selected => (Component.finishNative
              (guardedRecordWord reserve route decode (.inr (selected.worldOwner, .inr raw)))).run (recordMask before)) := by
  cases query with
  | inl operation => rfl
  | inr input =>
    rcases input with ⟨owner, operation⟩
    cases operation <;> simp only [recordQueries, StateT.run_bind, get_native_run, pure_bind]
    all_goals
      have beacons : (maskNative before.1.1).beacons = before.1.1.beacons := rfl
      rw [beacons]
      cases found : before.1.1.beacons[owner]? <;> rfl

private theorem source_record_queries_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordH setup codec reserve route query).run before =
      (match query with
      | .inl operation => (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH setup codec reserve route (.inl operation))).run before
      | .inr (owner, .inl plain) => match before.1.1.beacons[owner]? with
          | none => pure (none, sourceRecordMask before)
          | some selected => (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH setup codec reserve route
                (.inr (selected.worldOwner, .inl plain)))).run (sourceRecordMask before)
      | .inr (owner, .inr raw) => match before.1.1.beacons[owner]? with
          | none => pure (.None, sourceRecordMask before)
          | some selected => (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordWorkH setup codec reserve route
                (.inr (selected.worldOwner, .inr raw)))).run (sourceRecordMask before)) := by
  cases query with
  | inl operation => rfl
  | inr input =>
    rcases input with ⟨owner, operation⟩
    cases operation <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordH,
      StateT.run_bind, native_record_get_run, pure_bind]
    all_goals
      have beacons : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1).beacons = before.1.1.beacons := rfl
      rw [beacons]
      cases found : before.1.1.beacons[owner]? <;> rfl

/-- Literal complete ordinary record routing restores the original native reply/Word marginal for every public query. Actual size guard, physical-owner choice and both original mask boundaries are internal, without caller admission/coherence/source promises. -/
theorem record_query_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((recordQueries reserve route codec.frameRead query).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordH setup codec reserve route query).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  rw [record_queries_run, source_record_queries_run]
  have beacons : (projectState key ctx.2.cache before).1.1.beacons = before.1.1.beacons := rfl
  cases query with
  | inl operation => exact masked_record_work_source setup codec reserve world stop direction ordinal route (.inl operation) before ctx held
  | inr input =>
    rcases input with ⟨owner, operation⟩
    cases operation with
    | inl plain =>
      dsimp only
      rw [beacons]
      cases found : before.1.1.beacons[owner]? with
      | none => simp only [simulateQ_pure, StateT.run_pure, map_pure, record_mask_source]
      | some selected =>
        change @Eq (ProbComp (Option RawCtxSourceSend.Encrypted ×
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) _ _
        have law := masked_record_work_source setup codec reserve world stop direction ordinal route
          (.inr (selected.worldOwner, .inl plain)) (recordMask before) ctx (BuildPreservation.mask_word_prefix key ctx before held)
        simp only [record_mask_source] at law
        convert law using 1
        rfl
    | inr raw =>
      dsimp only
      rw [beacons]
      cases found : before.1.1.beacons[owner]? with
      | none => simp only [simulateQ_pure, StateT.run_pure, map_pure, record_mask_source]
      | some selected =>
        change @Eq (ProbComp (core.option.Option RawCtxWholeOwner.Decrypted ×
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) _ _
        have law := masked_record_work_source setup codec reserve world stop direction ordinal route
          (.inr (selected.worldOwner, .inr raw)) (recordMask before) ctx (BuildPreservation.mask_word_prefix key ctx before held)
        simp only [record_mask_source] at law
        convert law using 1
        rfl


/-- Every actual complete ordinary record query internally preserves the changing Word/CTX Prefix, including Get's missing-owner mask and the same selected physical operation. No caller routing/body/source/poststate certificate is used. -/
theorem record_query_prefix
    (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordQueries reserve route decode query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [record_queries_run] at supported
  cases query with
  | inl operation =>
    exact masked_record_work_prefix crypto key kdf world stop direction ordinal reserve route decode
      (.inl operation) before ctx held result supported
  | inr input =>
    rcases input with ⟨owner, operation⟩
    cases operation with
    | inl plain =>
      dsimp only at supported
      cases found : before.1.1.beacons[owner]? with
      | none =>
        simp only [found, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact BuildPreservation.mask_word_prefix key ctx before held
      | some selected =>
        simp only [found] at supported
        exact masked_record_work_prefix crypto key kdf world stop direction ordinal reserve route decode
          (.inr (selected.worldOwner, .inl plain)) (recordMask before) ctx
          (BuildPreservation.mask_word_prefix key ctx before held) result supported
    | inr raw =>
      dsimp only at supported
      cases found : before.1.1.beacons[owner]? with
      | none =>
        simp only [found, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact BuildPreservation.mask_word_prefix key ctx before held
      | some selected =>
        simp only [found] at supported
        exact masked_record_work_prefix crypto key kdf world stop direction ordinal reserve route decode
          (.inr (selected.worldOwner, .inr raw)) (recordMask before) ctx
          (BuildPreservation.mask_word_prefix key ctx before held) result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_guarded_record_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_guarded_record_actual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordQueries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_guarded_record_actual includes [
  Functor.map_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordQueries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guardedRecordWord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_guarded_record_actual]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.masked_record_work_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordQueries includes [
  BeaconcryptCore.Computational.CborRecordWorldClient.refusal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordQueries excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

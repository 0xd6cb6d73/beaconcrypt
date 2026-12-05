-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadJoinCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient
import BeaconcryptCore.Computational.RegistrationNativePlatformBoundPublication
/-! Full source initial-record journal. Original prefix joining and allocation occur before the actual AEAD/hash/writer journal. Erasing the journal recovers the literal native callback through overflow, allocation refusal and every later Rust result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal (project)
open RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource (platform hash)
open RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform (lift)
variable {P E : Type}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

noncomputable def fromAead (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) : StateT (P × SourceState) ProbComp (RustM RegistrationServerRecordExecutor.Result) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare
    (fun bytes size => lift (allocation bytes size)) pending.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
    (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.suffix source writer pending)

noncomputable def record (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (seed : PqxdhRecordLiftSeed.Seed) : StateT (P × SourceState) ProbComp (RustM RegistrationServerRecordExecutor.Result) :=
  fromAead source allocation writer (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed)

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))

include converted length

private theorem native_prepare (pending : registration.ServerRecordAead) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => platform (allocation bytes size)))
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
      (fun request => platform (writer request)) pending =
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare
      (fun bytes size => platform (allocation bytes size)) pending.state.candidate.previous_state
      (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.sourceSuffix source failure erased writer pending) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx source view converted failure length]
  apply congrArg (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare _ _ _)
  funext plaintext
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.sourceSuffix
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.plaintext_ctx source failure hash erased
    (fun request => platform (writer request)) pending plaintext
    ((length _ _ _ _).trans (by simpa only [TranscriptAuthParts.absSlice, List.length_map] using plaintext.property))]

/-- The complete actual native record callback is recovered by erasing only its private operational journal; no nonce freshness or successful-allocation premise is used. -/
theorem erase (pending : registration.ServerRecordAead) (before : P × SourceState) :
    Prod.map id project <$> (fromAead source allocation writer pending).run before =
      (RegistrationNativePlatformSourceRecord.fromAeadWithHash
        (RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => platform (allocation bytes size)))
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
        (fun request => platform (writer request)) pending).run (project before) := by
  rw [native_prepare source view converted failure length allocation erased writer]
  unfold fromAead
  cases plain : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context with
  | Single bytes =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.source source failure erased writer pending bytes before
      ((length _ _ _ _).trans (by simpa only [TranscriptAuthParts.absSlice, List.length_map] using bytes.property))
  | Prefixed header application =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare, StateT.run_bind, map_bind]
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform.join,
      RegistrationNativePlatformPublicAdapterInitialPayloadJoinCache.join]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform.lift, platform, StateT.run, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error | div => simp only [pure_apply, map_pure, Prod.map, id_eq, project]
    | ok optional => cases optional with
      | none => simp only [pure_apply, map_pure, Prod.map, id_eq, project]
      | some bytes =>
        exact RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.source source failure erased writer pending bytes (after, before.2)
          ((length _ _ _ _).trans (by simpa only [TranscriptAuthParts.absSlice, List.length_map] using bytes.property))

omit primitive converted length in
/-- The complete actual key-free initial record keeps the full source operational journal through prefix allocation and every writer result before nonce stop. -/
theorem client (decode : RawDecoder) (pending : registration.ServerRecordAead)
    (placeholder : ratchet.RatchetMaterial) (before : P × SourceState)
    (fresh : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending ∉ before.2.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending))
      ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.Post.ofPending pending) placeholder
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending)).run before.1)).run before.2 =
      (fun result => ((some result.1, result.2.1), result.2.2)) <$> (fromAead source allocation writer pending).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost fromAead
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.Post.ofPending]
  cases plain : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context with
  | Single bytes => exact RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.client source decode writer pending bytes placeholder before fresh
  | Prefixed header application =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare,
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare, StateT.run, simulateQ_bind, bind_apply, map_bind]
    have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins source.crypto
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending) decode
      (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before.1) before.2
    dsimp only [StateT.run] at coins
    rw [coins, RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform.join]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform.lift, StateT.run, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error | div => simp only [simulateQ_pure, pure_apply, map_pure]
    | ok optional => cases optional with
      | none => simp only [simulateQ_pure, pure_apply, map_pure]
      | some bytes => exact RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.client source decode writer pending bytes placeholder (after, before.2) fresh

/-- The actual supplied-material record installs its complete private journal after the literal source KDF resumes; erasure is exact without a freshness premise. -/
theorem joined_erase (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (seed : PqxdhRecordLiftSeed.Seed) (before : P × SourceState) :
    Prod.map id project <$> (record source allocation writer initial material seed).run before =
      (RegistrationNativePlatformBoundPublication.record
        (RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => platform (allocation bytes size)))
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
        (fun request => platform (writer request)) initial (PqxdhDeploymentHiddenLayout.joinOutput material seed)).run (project before) := by
  unfold record RegistrationNativePlatformBoundPublication.record
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected initial material seed
  dsimp only [PqxdhDeploymentHiddenLayout.joinOutput] at selected ⊢
  rw [selected]
  exact erase source view converted failure length allocation erased writer _ before

omit primitive converted length in
/-- The complete key-free initial record client agrees with the full source journal at the actual key32/nonce12/seed64 split, before its explicit nonce stop. -/
theorem joined_client (decode : RawDecoder) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (key : CtxKey) (nonce : CtxNonce)
    (seed : PqxdhRecordLiftSeed.Seed) (before : P × SourceState) (fresh : nonce ∉ before.2.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode source.crypto key)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before.1)).run before.2 =
      (fun result => ((some result.1, result.2.1), result.2.2)) <$> (record source allocation writer initial (key, nonce) seed).run before := by
  have args := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_arguments initial (key, nonce) seed
  have postRun := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_joined initial key nonce seed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected] at postRun
  have clientBody : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed =
      RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.Post.ofPending
          (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed)) placeholder nonce := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
    rw [← postRun]
    rfl
  rw [clientBody]
  have localFresh : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce
      (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) ∉ before.2.selected.1.usedNonces := args.2.symm ▸ fresh
  have actual := client source allocation writer decode
    (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) placeholder before localFresh
  rw [args.1, args.2] at actual
  exact actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.joined_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.joined_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.joined_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.joined_client

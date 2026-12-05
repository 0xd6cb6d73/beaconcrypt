-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder
/-! Source-only operational initial-seal instrumentation. Actual pending source material is used only by this source interpreter. The native writer and every native result remain literal, while the complete selected component history survives for later adaptive callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post key nonce context fromRecord)
open RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource (platform hash)
variable {P : Type}

def input (pending : registration.ServerRecordAead) (plaintext : Slice U8) : CtxSealInput :=
  ⟨nonce pending, context pending, TranscriptAuthParts.absSlice plaintext⟩

def project (before : P × SourceState) : P × CtxRO.QueryCache := (before.1, before.2.cache)

/-- Exact cache output of the actual selected-seal journal update. -/
theorem after_cache (before : SourceState) (request : CtxSealInput) (sealed : CtxRomRecord) (cache : CtxRO.QueryCache) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before request sealed cache).cache = cache := rfl

/-- Every actual source seal records its nonce even if the later native writer refuses, fails or diverges. -/
theorem after_nonce (before : SourceState) (request : CtxSealInput) (sealed : CtxRomRecord) (cache : CtxRO.QueryCache) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before request sealed cache).selected.1.usedNonces =
      request.nonce :: before.selected.1.usedNonces := rfl

/-- The source journal retains the complete earlier raw/replay/public and known histories while recording exactly this real seal and its private commitment suffix. -/
theorem after_histories (before : SourceState) (request : CtxSealInput) (sealed : CtxRomRecord) (cache : CtxRO.QueryCache) :
    let after := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before request sealed cache
    after.selected.1 = { before.selected.1 with
      usedNonces := request.nonce :: before.selected.1.usedNonces
      successfulSeals := ⟨request, sealed⟩ :: before.selected.1.successfulSeals
      privateInputs := CtxSplitCache.outerSuffix request.nonce request.context sealed.tag :: before.selected.1.privateInputs } ∧
      after.selected.2 = before.selected.2 ∧ after.others = before.others := by
  exact ⟨rfl, rfl, rfl⟩

noncomputable def suffix (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) :
    StateT (P × SourceState) ProbComp (RustM RegistrationServerRecordExecutor.Result) := fun before => do
  let sealed ← (simulateQ ctxRandomOracle (ctxSeal source.crypto (key pending) (input pending plaintext))).run before.2.cache
  let written ← (fromRecord writer pending sealed.1).run before.1
  pure (written.1, (written.2,
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before.2 (input pending plaintext) sealed.1 sealed.2))

/-- Once the literal source AEAD has run, its nonce receipt survives every later native writer result, including Rust failure and divergence. -/
theorem nonce_retained (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (before : P × SourceState)
    (result : RustM RegistrationServerRecordExecutor.Result × (P × SourceState))
    (supported : result ∈ support ((suffix source writer pending plaintext).run before)) :
    nonce pending ∈ result.2.2.selected.1.usedNonces := by
  simp only [suffix, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨sealed, _sealedSupported, written, _writtenSupported, produced⟩ := supported
  simp only [mem_support_pure_iff] at produced
  cases produced
  rw [after_nonce]
  exact List.mem_cons_self

variable [primitive : AdapterSealPrimitive.Operations]

/-- Erasing only the added source journal gives the literal actual AEAD/hash/writer suffix, with no freshness premise. -/
theorem source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure : primitive.Error)
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (before : P × SourceState)
    (fits : (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base source pending plaintext).1.length ≤ Usize.max) :
    Prod.map id project <$> (suffix source writer pending plaintext).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.sourceSuffix source failure erased writer pending plaintext).run
        (project before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.sourceSuffix
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.plaintext_ctx source failure hash erased
    (fun request => platform (writer request)) pending plaintext fits]
  rw [StateT.run_bind, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash_program]
  simp only [suffix, StateT.run, input, project, map_bind, bind_map_left, map_pure, Prod.map, id_eq, after_cache]
  apply bind_congr
  intro sealed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.fromRecord_platform]
  simp only [platform, StateT.run, map_eq_bind_pure_comp]
  rfl

omit primitive in
/-- Before the explicit repeated-nonce stop, the key-free executable client has the complete actual source journal, including all private operational histories. -/
theorem client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (placeholder : ratchet.RatchetMaterial)
    (before : P × SourceState) (fresh : nonce pending ∉ before.2.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode source.crypto (key pending))
      ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer (Post.ofPending pending) placeholder (input pending plaintext)).run before.1)).run before.2 =
      (fun result => ((some result.1, result.2.1), result.2.2)) <$> (suffix source writer pending plaintext).run before := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_fresh source.crypto (key pending) decode writer
    (Post.ofPending pending) placeholder (input pending plaintext) before.1 before.2 fresh]
  simp only [suffix, StateT.run, map_bind, map_pure]
  apply bind_congr
  intro sealed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_cache' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_nonce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_nonce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_histories' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_histories

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.nonce_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.nonce_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.client

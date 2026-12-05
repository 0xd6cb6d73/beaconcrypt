-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadJoinCache
import BeaconcryptCore.Computational.RegistrationNativePlatformBoundPublication
/-! The literal current initial AEAD callback, including its fallible prefix allocation, is compiled to the ordinary selected-key client. All Rust results and platform/cache effects remain exact before the separately accounted selected nonce stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
open RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource (platform hash)
variable {P E : Type}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

variable [primitive : AdapterSealPrimitive.Operations]

/-- The actual initial callback compiles through every allocation branch, with only component histories erased. -/
theorem post_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (placeholder : ratchet.RatchetMaterial)
    (previous : P) (before : SourceState)
    (fresh : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending))
        ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer (Post.ofPending pending) placeholder
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending)).run previous)).run before =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformSourceRecord.fromAeadWithHash
          (RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => platform (allocation bytes size)))
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
          (fun request => platform (writer request)) pending).run (previous, before.cache) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx source view converted failure length]
  have fits (plaintext : Slice U8) :
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base source pending plaintext).1.length ≤ Usize.max :=
    (length _ _ _ _).trans (by simpa only [TranscriptAuthParts.absSlice, List.length_map] using plaintext.property)
  have next (plaintext : Slice U8) (state : P) :=
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_source source failure decode erased writer
      pending plaintext placeholder state before fresh (fits plaintext)
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.sourceSuffix at next
  simp_rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.plaintext_ctx source failure hash erased
    (fun request => platform (writer request)) pending _ (fits _)] at next
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost
  simp only [Post.ofPending]
  cases plain : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context with
  | Single bytes =>
    dsimp only [RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare, StateT.run]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare]
    convert next bytes previous using 1
    all_goals rfl
  | Prefixed header application =>
    dsimp only [RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare, StateT.run]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare, simulateQ_bind, bind_apply, map_bind]
    have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins source.crypto
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending) decode
      (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run previous) before
    dsimp only [StateT.run] at coins
    rw [coins, RegistrationNativePlatformPublicAdapterInitialPayloadJoinCache.join]
    simp only [platform, StateT.run, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error | div => simp only [simulateQ_pure, pure_apply, map_pure]
    | ok optional => cases optional with
      | none => simp only [simulateQ_pure, pure_apply, map_pure]
      | some bytes => exact next bytes after

/-- The complete current supplied-material record continuation compiles to the key-free client at its actual key32/nonce12/seed64 split. -/
theorem joined (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (previous : P) (before : SourceState)
    (fresh : nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run previous)).run before =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformBoundPublication.record
          (RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => platform (allocation bytes size)))
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
          (fun request => platform (writer request)) initial (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed)).run
            (previous, before.cache) := by
  have args := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_arguments initial (key, nonce) seed
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected initial (key, nonce) seed
  have postRun := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_joined initial key nonce seed
  rw [selected] at postRun
  have client : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed =
      RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer
        (Post.ofPending (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed)) placeholder nonce := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
    rw [← postRun]
    rfl
  rw [client]
  unfold RegistrationNativePlatformBoundPublication.record
  dsimp only [PqxdhDeploymentHiddenLayout.joinOutput] at selected ⊢
  rw [selected]
  have fresh' : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce
      (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) ∉ before.selected.1.usedNonces :=
    args.2.symm ▸ fresh
  have actual := post_source source view converted failure length allocation decode erased writer
    (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) placeholder previous before fresh'
  rw [args.1, args.2] at actual
  exact actual

/-- An actual admitted Server completion supplies the source role and unused-coordinate erasure internally before the same selected record compilation. -/
theorem supplied (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin) (availability : pqxdh.KeyIdAvailability)
    (agreement : agreement.ServerAgreement) (application : Slice U8) (initial : registration.ServerInitialKdf)
    (began : RegistrationAd.ServerAdmission control pin availability agreement application initial)
    (left key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (placeholder : ratchet.RatchetMaterial) (previous : P) (before : SourceState)
    (fresh : nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer
          (RegistrationBoundKeySchedule.publicInitial initial) placeholder nonce seed).run previous)).run before =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformBoundPublication.supplied
          (RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => platform (allocation bytes size)))
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
          (fun request => platform (writer request)) initial left seed.2 (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed).1).run
            (previous, before.cache) := by
  rw [RegistrationNativePlatformBoundPublication.supplied_factored _ _ _ control pin availability agreement application initial began]
  exact joined source view converted failure length allocation decode erased writer
    (RegistrationBoundKeySchedule.publicInitial initial) placeholder key nonce seed previous before fresh

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.post_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.post_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.supplied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.supplied

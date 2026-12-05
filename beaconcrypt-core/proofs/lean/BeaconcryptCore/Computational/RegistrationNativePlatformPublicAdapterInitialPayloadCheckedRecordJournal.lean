-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal
/-! A complete checked source record. Its separate nonce stop follows the literal prefix allocation; failed allocation remains a native result. The source-only record uses the actual reached pending descriptor, shared cache and complete private operational journal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post key nonce)
open RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform (lift)
variable {P E : Type}
abbrev Result := Option (RustM RegistrationServerRecordExecutor.Result)

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl
private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

noncomputable def prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT (P × SourceState) ProbComp Result) :
    StateT (P × SourceState) ProbComp Result := fun before =>
  match plaintext with
  | .Single bytes => (next bytes).run before
  | .Prefixed header application => do
    let allocated ← ((AdapterSealJoinBytes.join (fun bytes size => lift (allocation bytes size))
      (Std.Array.to_slice header) application).run).run before
    match allocated.1 with
    | .fail error => pure (some (.fail error), allocated.2)
    | .div => pure (some .div, allocated.2)
    | .ok none => pure (some (.ok (.Err previous)), allocated.2)
    | .ok (some bytes) => (next bytes).run allocated.2

noncomputable def fromAead (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) : StateT (P × SourceState) ProbComp Result :=
  prepare allocation pending.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
    (RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal.suffix source writer pending)

noncomputable def record (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (seed : PqxdhRecordLiftSeed.Seed) : StateT (P × SourceState) ProbComp Result :=
  fromAead source allocation writer (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed)

/-- The actual full key-free initial record is the checked source journal on every nonce branch. The stop occurs only after successful original prefix allocation. -/
theorem client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (decode : RawDecoder) (pending : registration.ServerRecordAead)
    (placeholder : ratchet.RatchetMaterial) (before : P × SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (sourceImpl true decode source.crypto (key pending))
        ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer
          (Post.ofPending pending) placeholder (nonce pending)).run before.1)).run before.2 =
      (fromAead source allocation writer pending).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost fromAead
  simp only [Post.ofPending]
  cases plain : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context with
  | Single bytes => exact RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal.client source decode writer pending bytes placeholder before
  | Prefixed header application =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare,
      prepare, StateT.run, simulateQ_bind, bind_apply, map_bind]
    have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins source.crypto
      (key pending) decode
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
      | some bytes => exact RegistrationNativePlatformPublicAdapterInitialPayloadCheckedSealJournal.client source decode writer pending bytes placeholder (after, before.2)

/-- The actual supplied-material client and complete checked source journal agree without any freshness, allocation or source-success assumption. -/
theorem joined_client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (decode : RawDecoder) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (key : CtxKey) (nonce : CtxNonce)
    (seed : PqxdhRecordLiftSeed.Seed) (before : P × SourceState) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (sourceImpl true decode source.crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before.1)).run before.2 =
      (record source allocation writer initial (key, nonce) seed).run before := by
  have args := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_arguments initial (key, nonce) seed
  have postRun := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_joined initial key nonce seed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected] at postRun
  have clientBody : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed =
      RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer
        (Post.ofPending (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed)) placeholder nonce := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
    rw [← postRun]
    rfl
  rw [clientBody]
  have actual := client source allocation writer decode
    (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) placeholder before
  rw [args.1, args.2] at actual
  exact actual

/-- Before the source nonce-stop event, the checked source record equals its literal unfiltered source journal, retaining its entire operational state. -/
theorem fresh (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (decode : RawDecoder) (pending : registration.ServerRecordAead)
    (placeholder : ratchet.RatchetMaterial) (before : P × SourceState)
    (unused : nonce pending ∉ before.2.selected.1.usedNonces) :
    (fromAead source allocation writer pending).run before =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.fromAead source allocation writer pending).run before := by
  rw [← client source allocation writer decode pending placeholder before,
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournal.client source allocation writer decode pending placeholder before unused]
  simp only [Functor.map_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal.joined_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal.joined_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal.fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal.fresh

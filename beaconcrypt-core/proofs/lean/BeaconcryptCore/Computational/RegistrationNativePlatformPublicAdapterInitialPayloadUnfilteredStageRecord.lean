-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordReceipts
/-! Literal native prefix allocation, source-selected sealing and native writer with the full operational journal and actual World ledger. Its explicit nonce stop follows successful original plaintext allocation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (ctx)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (external publicProject)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal (externalSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient (external_source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post key nonce)
variable {n : Nat} {P E : Type}
abbrev Result := Option (RustM RegistrationServerRecordExecutor.Result)

noncomputable def prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT (P × State n) ProbComp Result) : StateT (P × State n) ProbComp Result :=
  match plaintext with
  | .Single bytes => next bytes
  | .Prefixed header application => do
    let allocated ← externalSource (AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run
    match allocated with
    | .fail error => pure (some (.fail error))
    | .div => pure (some .div)
    | .ok none => pure (some (.ok (.Err previous)))
    | .ok (some bytes) => next bytes

/-- Original prefix allocation and every native result retain the complete operational history and charged World state before the next source step. -/
theorem prepare_source
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) Result)
    (actualNext : Slice U8 → StateT (P × State n) ProbComp Result)
    (correct : ∀ bytes state, (evaluate (ctx decode crypto key) (next bytes)).run state = (actualNext bytes).run state)
    (before : P × State n) :
    (evaluate (ctx decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous plaintext next)).run before =
      (prepare allocation previous plaintext actualNext).run before := by
  cases plaintext with
  | Single bytes => exact correct bytes before
  | Prefixed header application =>
    have repacked : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous
        (.Prefixed header application) next =
        (do let allocated ← external (AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run
            match allocated with
            | .fail error => pure (some (.fail error))
            | .div => pure (some .div)
            | .ok none => pure (some (.ok (.Err previous)))
            | .ok (some bytes) => next bytes) := by
      funext prior
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare, external,
        StateT.run, StateT.monad_bind_def, StateT.bind]
      apply bind_congr
      rintro ⟨reply, after⟩
      cases reply with
      | fail error | div => rfl
      | ok optional => cases optional <;> rfl
    rw [repacked]
    unfold prepare
    rw [(evaluate_hom _).map_bind]
    simp only [StateT.run_bind]
    rw [external_source]
    apply bind_congr
    intro result
    cases result.1 with
    | fail error | div => simp only [(evaluate_hom _).map_pure, StateT.run_pure]
    | ok optional => cases optional with
      | none => simp only [(evaluate_hom _).map_pure, StateT.run_pure]
      | some bytes => exact correct bytes result.2


/-- The full actual selected record has the literal source pending descriptor, exact original allocator/writer effects and complete operational history on every nonce branch. -/
theorem client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (placeholder : ratchet.RatchetMaterial)
    (before : P × State n) :
    (evaluate (ctx decode source.crypto (key pending))
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer
        (Post.ofPending pending) placeholder (nonce pending))).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.fromAead source allocation writer pending).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.fromAead
  apply prepare_source
  intro bytes state
  simpa only [StateT.run_map, Prod.map, id_eq,
    RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input,
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context, Post.ofPending, Post.pending] using
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient.pending_source source decode writer pending bytes placeholder state

/-- The actual key32/nonce12/seed64 material split is restored only source-side. Its entire checked record and original World ledger agree with the key-free client without freshness or successful-allocation assumptions. -/
theorem joined_client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P × State n) :
    (evaluate (ctx decode source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.record source allocation writer initial (key, nonce) seed).run before := by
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
  have actual := client source decode allocation writer
    (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) placeholder before
  rw [args.1, args.2] at actual
  exact actual


variable [primitive : AdapterSealPrimitive.Operations]

/-- The literal current native record compiler is recovered from the actual key-free unfiltered client on every nonce, without a freshness premise. -/
theorem joined_erase
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P × State n) :
    Prod.map id publicProject <$>
      (evaluate (ctx decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation
          (RegistrationNativePlatformSourceCompletion.writeWith helper) initial placeholder nonce seed)).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
          (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run (publicProject before) := by
  rw [joined_client]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.record_source source view failure allocation erased helper
    converted length initial (key, nonce) seed placeholder before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.prepare_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.prepare_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.joined_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.joined_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.joined_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.joined_erase

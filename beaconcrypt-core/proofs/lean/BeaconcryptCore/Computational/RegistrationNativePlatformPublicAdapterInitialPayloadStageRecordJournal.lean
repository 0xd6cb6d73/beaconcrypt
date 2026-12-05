-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State ctx realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (external publicProject)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal (externalSource external_source suffix)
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


noncomputable def fromAead (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) : StateT (P × State n) ProbComp Result :=
  prepare allocation pending.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
    (fun plaintext => suffix source.crypto (key pending) writer pending
      (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext))

noncomputable def record (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (seed : PqxdhRecordLiftSeed.Seed) : StateT (P × State n) ProbComp Result :=
  fromAead source allocation writer (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed)

/-- The full actual selected record has the literal source pending descriptor, exact original allocator/writer effects and complete operational history on every nonce branch. -/
theorem client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (placeholder : ratchet.RatchetMaterial)
    (before : P × State n) :
    (evaluate (ctx decode source.crypto (key pending))
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer
        (Post.ofPending pending) placeholder (nonce pending))).run before =
      (fromAead source allocation writer pending).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost fromAead
  apply prepare_source
  intro bytes state
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.pending_source source decode writer pending bytes placeholder state

/-- The actual key32/nonce12/seed64 material split is restored only source-side. Its entire checked record and original World ledger agree with the key-free client without freshness or successful-allocation assumptions. -/
theorem joined_client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P × State n) :
    (evaluate (ctx decode source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed)).run before =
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
  have actual := client source decode allocation writer
    (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) placeholder before
  rw [args.1, args.2] at actual
  exact actual


variable [primitive : AdapterSealPrimitive.Operations]

/-- Erasing only the operational journal before its explicit nonce stop recovers the literal current record compiler, with the actual source platform, World charge and shared cache. -/
theorem joined_erase
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)
    (before : P × State n) (fresh : nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id publicProject <$>
      (record source allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) initial (key, nonce) seed).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
          (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run (publicProject before) := by
  rw [← joined_client source decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) initial placeholder key nonce seed before]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJoined.joined source view converted failure length
    allocation decode erased helper initial placeholder key nonce seed before fresh

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.prepare_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.prepare_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.joined_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.joined_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.joined_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.joined_erase

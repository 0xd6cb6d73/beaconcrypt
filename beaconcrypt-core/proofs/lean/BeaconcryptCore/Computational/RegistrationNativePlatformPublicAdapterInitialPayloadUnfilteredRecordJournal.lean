-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal
/-! Complete literal native initial record with an unfiltered operational journal. Original prefix allocation precedes the actual AEAD/hash/writer even on nonce reuse; native erasure has no freshness premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (publicProject)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal (externalSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post key nonce)
variable {n : Nat} {P E : Type}
abbrev Result := Option (RustM RegistrationServerRecordExecutor.Result)

noncomputable def fromAead (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) : StateT (P × State n) ProbComp Result :=
  RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.prepare allocation pending.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
    (fun plaintext => some <$> RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix source writer pending plaintext)

private theorem prepare_source
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT (P × State n) ProbComp Result)
    (actualNext : Slice U8 → StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) Result)
    (correct : ∀ bytes state, Prod.map id publicProject <$> (next bytes).run state =
      (evaluate realEffects (actualNext bytes)).run (publicProject state))
    (before : P × State n) :
    Prod.map id publicProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.prepare allocation previous plaintext next).run before =
      (evaluate realEffects (RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.realPrepare allocation previous plaintext actualNext)).run
        (publicProject before) := by
  cases plaintext with
  | Single bytes => exact correct bytes before
  | Prefixed header application =>
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.prepare
      RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.realPrepare
    rw [(evaluate_hom _).map_bind]
    simp only [StateT.run_bind, map_bind]
    rw [← RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.external_project
      (AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run before]
    simp only [bind_map_left, Prod.map, id_eq]
    apply bind_congr
    intro result
    cases result.1 with
    | fail error | div => simp only [(evaluate_hom _).map_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
    | ok optional => cases optional with
      | none => simp only [(evaluate_hom _).map_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
      | some bytes => exact correct bytes result.2

/-- The complete unfiltered initial source record is the literal current native AEAD/hash/writer body and its original World/platform/cache effects on every nonce, including all earlier allocation failures. -/
theorem from_aead_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (placeholder : ratchet.RatchetMaterial) (before : P × State n) :
    Prod.map id publicProject <$> (fromAead source allocation writer pending).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.fromAead source allocation writer pending)).run
          (publicProject before) := by
  have actual := prepare_source allocation pending.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
    (fun plaintext => some <$> RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix source writer pending plaintext)
    (fun plaintext => RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.realClient source.crypto (key pending) writer
      (Post.ofPending pending) placeholder (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext))
    (fun plaintext state => by
      simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using
        RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_source source writer pending plaintext placeholder state)
    before
  change Prod.map id publicProject <$> (fromAead source allocation writer pending).run before =
    (evaluate realEffects (RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.realFromPost source.crypto
      (key pending) allocation writer (Post.ofPending pending) placeholder (nonce pending))).run (publicProject before) at actual
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.from_pending] at actual
  simpa only [(evaluate_hom _).map_map, StateT.run_map, Prod.map, id_eq] using actual


noncomputable def record (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (seed : PqxdhRecordLiftSeed.Seed) : StateT (P × State n) ProbComp Result :=
  fromAead source allocation writer (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial material seed)

variable [primitive : AdapterSealPrimitive.Operations]

/-- The whole unfiltered source record erases to the literal current RecordCompiler at its actual supplied material/seed, without a nonce-freshness or successful-allocation premise. -/
theorem record_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (material : PqxdhDeploymentHiddenLayout.Material)
    (seed : PqxdhRecordLiftSeed.Seed) (placeholder : ratchet.RatchetMaterial) (before : P × State n) :
    Prod.map id publicProject <$>
      (record source allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) initial material seed).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
          (PqxdhDeploymentHiddenLayout.joinOutput material seed))).run (publicProject before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.record_source source view failure allocation helper converted length erased]
  unfold record RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.record
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected initial material seed
  dsimp only [PqxdhDeploymentHiddenLayout.joinOutput] at selected ⊢
  rw [selected]
  exact from_aead_source source allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) _ placeholder before

omit primitive in
/-- The checked record tests nonce reuse only in its reached source sealing continuation; actual prefix allocation and every earlier native failure stay ahead of that test. -/
theorem checked_boundary (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.fromAead source allocation writer pending =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.prepare allocation pending.state.candidate.previous_state
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
        (fun plaintext (before : P × State n) =>
          if nonce pending ∈ before.2.2.selected.1.usedNonces then pure (none, before)
          else (fun result => (some result.1, result.2)) <$>
            (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix source writer pending plaintext).run before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal.fromAead
  congr 1
  funext plaintext before
  exact RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_checked source writer pending plaintext before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.from_aead_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.from_aead_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.checked_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.checked_boundary

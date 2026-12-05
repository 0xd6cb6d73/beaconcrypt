-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative
/-! The entire current selected initial record, including actual fallible prefix allocation and stateful writer work, is compared directly with the original restricted record compiler under the charged source World interpreter. No caller source-run equation or resource certificate is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJoined
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State ctx realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (publicProject)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
variable {n : Nat} {P E : Type}

/-- The actual source post-material capability determines the charged seal/writer execution, preserving every original result and platform/World/cache poststate. -/
theorem post_source
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (placeholder : ratchet.RatchetMaterial)
    (before : P × State n)
    (fresh : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id publicProject <$>
      (evaluate (ctx decode source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending))
        (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer (Post.ofPending pending)
          placeholder (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending))).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.fromAead source allocation writer pending)).run
          (publicProject before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.from_post_source decode source.crypto
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending) allocation writer (Post.ofPending pending) placeholder
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending) before fresh
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.from_pending] at actual
  simpa only [(evaluate_hom _).map_map, StateT.run_map, Prod.map] using actual

variable [primitive : AdapterSealPrimitive.Operations]

/-- The actual selected-key initial record is the original literal restricted record compiler at key32/nonce12/seed64, with its exact World effect ledger and all failed allocator/writer outcomes. -/
theorem joined
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)
    (before : P × State n) (fresh : nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id publicProject <$>
      (evaluate (ctx decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation
          (RegistrationNativePlatformSourceCompletion.writeWith helper) initial placeholder nonce seed)).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
          (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run (publicProject before) := by
  have arguments := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_arguments initial (key, nonce) seed
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending_selected initial (key, nonce) seed
  have postRun := RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post_joined initial key nonce seed
  rw [selected] at postRun
  have client : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation
      (RegistrationNativePlatformSourceCompletion.writeWith helper) initial placeholder nonce seed =
      RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper)
        (Post.ofPending (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed)) placeholder nonce := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
    rw [← postRun]
    rfl
  rw [client, RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.record_source source view failure allocation helper converted length]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.record
  dsimp only [PqxdhDeploymentHiddenLayout.joinOutput] at selected ⊢
  rw [selected]
  have actual := post_source source decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
    (RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.pending initial (key, nonce) seed) placeholder before
    (arguments.2.symm ▸ fresh)
  rw [arguments.1, arguments.2] at actual
  exact actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJoined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJoined.post_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJoined.post_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJoined.joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJoined.joined

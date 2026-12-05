-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger
/-! Literal source record work is reified before probabilistic interpretation. Its allocator and writer keep the original external-coin branch, while the commitment is one original restricted World hash. Thus later charged source comparisons preserve the actual effect bill rather than infer it from an output distribution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects
open BeaconcryptCore.Refinement
open CtxRomAuth
open RegistrationNativePlatformEffectCompiler (Spec compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
variable {n : Nat} {P E A B : Type}

private theorem compile_pure (value : A) : compile (n := n) (pure value : StateT P ProbComp A) = pure value := by
  funext before
  simp only [compile, StateT.run_pure, simulateQ_pure]
  rfl

private theorem compile_bind (work : StateT P ProbComp A) (next : A → StateT P ProbComp B) :
    compile (n := n) (work >>= next) = (compile work >>= fun value => compile (next value)) := by
  funext before
  simp only [compile, StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind]

theorem compile_hom : Cslib.IsMonadHom (StateT P ProbComp) (StateT P (OracleComp (Spec n))) compile :=
  .mk' compile_pure compile_bind

def hash : QueryImpl CtxRO (StateT P (OracleComp (Spec n))) :=
  fun query => StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.hash query)

/-- The original mutable source commitment is exactly the explicit restricted hash request, before any oracle interpretation. -/
theorem hash_source (erased transcript : commitment.CommitmentTranscript) :
    RegistrationNativePlatformSourceHashLower.hashing (RegistrationNativePlatformEffectCompiler.effect (n := n) (Platform := P)) erased transcript =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased transcript := by
  unfold RegistrationNativePlatformSourceHashLower.hashing RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback
  rw [map_eq_bind_pure_comp]
  rfl

noncomputable def fromAead
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) : StateT P (OracleComp (Spec n)) (RustM RegistrationServerRecordExecutor.Result) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare
    (fun bytes size => compile (allocation bytes size)) pending.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
    (fun plaintext => do
      let sealed ← simulateQ hash (ctxSeal source.crypto
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
        ⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending,
          RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending, TranscriptAuthParts.absSlice plaintext⟩)
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
        (fun request => compile (writer request)) pending sealed)

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- All original allocator branches are retained while the source-local AEAD/commitment suffix is exposed at its actual CTX hash. -/
theorem from_aead_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (erased : commitment.CommitmentTranscript) (pending : registration.ServerRecordAead) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (fun request => compile (RegistrationNativePlatformSourceSealLower.sealing source view failure allocation request))
      (RegistrationNativePlatformSourceHashLower.hashing RegistrationNativePlatformEffectCompiler.effect erased)
      (fun request => compile (RegistrationNativePlatformSourceCompletion.writeWith helper request)) pending =
      fromAead (n := n) source allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) pending := by
  have sealing : (fun request => compile (n := n)
      (RegistrationNativePlatformSourceSealLower.sealing source view failure allocation request)) =
      RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => compile (allocation bytes size)) :=
    funext (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.seal_map
      compile_hom source view failure allocation request)
  have hashing : RegistrationNativePlatformSourceHashLower.hashing (RegistrationNativePlatformEffectCompiler.effect (n := n) (Platform := P)) erased =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased :=
    funext (hash_source erased)
  rw [sealing, hashing]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx source view converted failure length
    (fun bytes size => compile (allocation bytes size)) hash erased
    (fun request => compile (RegistrationNativePlatformSourceCompletion.writeWith helper request)) pending

omit primitive in
/-- The exact source record writer continuation commutes with the explicit original external-coin compiler. -/
theorem from_record_source
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (sealed : CtxRomRecord) :
    compile (n := n) (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer pending sealed) =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
        (fun request => compile (writer request)) pending sealed := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases converted : RegistrationRecordPrimitives.sealedBytes (some (sealed.body, sealed.tag)) with
  | none => exact compile_pure _
  | some pair => exact RegistrationNativePlatformServerRecord.fromWrite_map compile_hom writer _

noncomputable def record (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output) :
    StateT P (OracleComp (Spec n)) (RustM RegistrationServerRecordExecutor.Result) :=
  RegistrationNativePlatformServerRecord.continueResult
    (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ output.2))
      (RawCtxKdfRequestTable.fullResponse output.1))
    (fromAead source allocation (RegistrationNativePlatformSourceCompletion.writeWith helper))

/-- The whole current restricted record compiler has this explicit source free-effect form, including every failed admission and prefix allocation. -/
theorem record_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (erased : commitment.CommitmentTranscript) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) :
    RegistrationNativePlatformRecordCompiler.record (n := n) source view failure allocation erased helper initial output =
      record source allocation helper initial output := by
  unfold RegistrationNativePlatformRecordCompiler.record RegistrationNativePlatformBoundPublication.record record
  cases selected : RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
      (RawCtxSelectedInitialConstructor.response64 (RegistrationBoundKeySchedule.zero ++ output.2))
      (RawCtxKdfRequestTable.fullResponse output.1) with
  | fail error | div => rfl
  | ok result => cases result with
    | Err previous => rfl
    | Ok pending => exact from_aead_source source view failure allocation helper converted length erased pending

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.from_aead_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.from_aead_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.from_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.from_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.compile_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.compile_hom

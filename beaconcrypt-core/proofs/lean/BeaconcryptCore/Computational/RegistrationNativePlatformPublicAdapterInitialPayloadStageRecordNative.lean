-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageJoinEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient
/-! The charged record comparison is normalized to the actual native record controller. The free-effect source retains every allocator/writer draw, the single source commitment hash and all native refusal/failure branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative
open BeaconcryptCore.Refinement
open CtxRomAuth
open RegistrationNativePlatformEffectCompiler (Spec compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects (compile_hom)
variable {n : Nat} {P E : Type}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem monad_lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (monadLift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The selected-client real interpretation is one literal source seal followed by the original stateful writer. -/
theorem real_client (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.realClient (n := n) crypto key writer post placeholder input =
      (some <$> (do
        let sealed ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.hash (ctxSeal crypto key input)
        fromRecord (fun request => compile (writer request)) (post.pending placeholder) sealed)) := by
  have lifted : RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.hash (n := n) (P := P) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.hash (n := n)).liftTarget (StateT P (OracleComp (Spec n))) := by
    funext query before
    rfl
  rw [lifted, simulateQ_liftTarget]
  funext before
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.realClient,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.localSeal,
    StateT.monad_bind_def, StateT.bind, lift_apply, monad_lift_apply,
    map_apply, bind_map_left, map_bind, Functor.map_map]
  apply bind_congr
  intro sealed
  have actual := congrArg (fun work => work.run before)
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.from_record_source (n := n) writer (post.pending placeholder) sealed)
  exact congrArg (Functor.map (fun result => (some result.1, result.2))) actual

/-- Moving the outer component option through the actual source prefix join preserves failed reservation, overflow, Rust failure and divergence. -/
theorem prepare_some
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp (Spec n)) (RustM RegistrationServerRecordExecutor.Result)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.realPrepare allocation previous plaintext (fun bytes => some <$> next bytes) =
      some <$> RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare
        (fun bytes size => compile (allocation bytes size)) previous plaintext next := by
  cases plaintext with
  | Single bytes => rfl
  | Prefixed header application =>
    dsimp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.realPrepare,
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare]
    conv_lhs =>
      arg 1
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageJoinEffects.join_map compile_hom]
    rw [map_bind]
    apply bind_congr
    intro result
    cases result with
    | fail error | div => simp only [map_pure]
    | ok optional => cases optional <;> simp only [map_pure]

/-- Once the target material has been consumed, the exact actual writer continuation ignores its placeholder while preserving every source effect. -/
theorem real_client_pending (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.realClient (n := n) crypto key writer (Post.ofPending pending) placeholder input =
      (some <$> (do
        let sealed ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.hash (ctxSeal crypto key input)
        fromRecord (fun request => compile (writer request)) pending sealed)) := by
  rw [real_client]
  congr 1

/-- The complete post-material real client is exactly the literal source record continuation, with the same free hash and original external-coin effects. -/
theorem from_pending
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (placeholder : ratchet.RatchetMaterial) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.realFromPost (n := n) source.crypto
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending) allocation writer
      (Post.ofPending pending) placeholder (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending) =
      some <$> RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects.fromAead source allocation writer pending := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.realFromPost
  simp_rw [real_client_pending]
  rw [prepare_some]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.real_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.real_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.prepare_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.prepare_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.real_client_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.real_client_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.from_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordNative.from_pending

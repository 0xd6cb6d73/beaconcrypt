-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord
/-! The charged selected initial record retains the original native signing-receipt prefix. This lift changes no allocator, helper, source randomness or World effect; it holds the already accumulated receipt list unchanged until the original publication compiler runs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State realEffects publicProject)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation ctx)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)
variable {n : Nat} {P E A B : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

section Retain
variable {m : Type → Type} [Monad m] [LawfulMonad m]

def retain (work : StateT P m A) : StateT (PublicState P) m A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

private theorem retain_pure (value : A) : retain (pure value : StateT P m A) = pure value := by
  funext before
  simp only [retain, StateT.run_pure, map_pure]
  rfl

private theorem retain_bind (work : StateT P m A) (next : A → StateT P m B) :
    retain (work >>= next) = (retain work >>= fun value => retain (next value)) := by
  funext before
  simp only [retain, StateT.run, StateT.monad_bind_def, StateT.bind, map_bind, bind_map_left]

private theorem retain_hom : Cslib.IsMonadHom (StateT P m) (StateT (PublicState P) m) retain :=
  .mk' retain_pure retain_bind

private theorem simulate_retain {I X : Type} {spec : OracleSpec I}
    (handler : QueryImpl spec (StateT P m)) (work : OracleComp spec X) :
    retain (simulateQ handler work) = simulateQ (fun query => retain (handler query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact retain_pure _
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, retain_bind, ih]

private theorem retain_helper
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P m)) (request : record_effects.RecordWriteRequest) :
    retain (RegistrationNativePlatformSourceCompletion.writeWith helper request) =
      RegistrationNativePlatformSourceCompletion.writeWith (fun query => retain (helper query)) request := by
  unfold RegistrationNativePlatformSourceCompletion.writeWith
  rw [retain_hom.map_map, simulate_retain]

end Retain

private theorem retain_compile (work : StateT P ProbComp A) :
    retain (RegistrationNativePlatformEffectCompiler.compile (n := n) work) =
      RegistrationNativePlatformEffectCompiler.compile (retain work) := by
  funext before
  simp only [retain, RegistrationNativePlatformEffectCompiler.compile, StateT.run, simulateQ_map]

private theorem retain_effect (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    retain (RegistrationNativePlatformEffectCompiler.effect (Platform := P) query) =
      RegistrationNativePlatformEffectCompiler.effect query := by
  funext before
  simp only [retain, RegistrationNativePlatformEffectCompiler.effect, StateT.run, lift_apply, Functor.map_map]

private theorem retain_hash (erased transcript : commitment.CommitmentTranscript) :
    retain (RegistrationNativePlatformSourceHashLower.hashing
      (RegistrationNativePlatformEffectCompiler.effect (n := n) (Platform := P)) erased transcript) =
      RegistrationNativePlatformSourceHashLower.hashing RegistrationNativePlatformEffectCompiler.effect erased transcript := by
  unfold RegistrationNativePlatformSourceHashLower.hashing
  rw [retain_hom.map_bind]
  simp only [retain_effect, retain_hom.map_pure]

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual source record compiler preserves the accumulated native signing receipts and calls the same allocator/helper on the same platform state. -/
theorem retain_record (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output) :
    retain (RegistrationNativePlatformRecordCompiler.record (n := n) source view failure allocation erased helper initial output) =
      RegistrationNativePlatformRecordCompiler.record source view failure
        (fun bytes size => retain (allocation bytes size)) erased (fun query => retain (helper query)) initial output := by
  unfold RegistrationNativePlatformRecordCompiler.record
  rw [RegistrationNativePlatformCtxStageMap.record retain_hom]
  congr 1
  · funext request
    rw [retain_compile, RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.seal_map retain_hom]
  · funext request
    rw [retain_compile, retain_helper]

omit primitive in
private theorem ctx_program (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) :
    simulateQ (implementation (n := n) decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx work) =
      simulateQ (ctx decode crypto key) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
    simulateQ_spec_query, implementation]

/-- The exact StageCompiler record prefix compiles to the original native receipt-preserving record on the same World ledger and cache; only private component histories are projected; no freshness premise is imposed. -/
theorem joined
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (decode : RawDecoder) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (key : CtxKey) (nonce : CtxNonce)
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.record allocation helper initial placeholder nonce)).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformBoundCompiler.liftPlatform
          (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
            (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) RegistrationBoundPublication.fixedSeed)))).run (publicProject before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.joined_erase source view converted failure length
    (fun bytes size => retain (allocation bytes size)) decode erased (fun query => retain (helper query)) initial placeholder key nonce
    RegistrationBoundPublication.fixedSeed before
  have writerEq : RegistrationNativePlatformSourceCompletion.writeWith (fun query => retain (helper query)) =
      (fun request => retain (RegistrationNativePlatformSourceCompletion.writeWith helper request)) :=
    funext (fun request => (retain_helper helper request).symm)
  rw [writerEq, ← retain_record source view failure allocation erased helper] at actual
  simp only [evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.record,
    ctx_program,
    RegistrationNativePlatformBoundCompiler.liftPlatform, retain, StateT.run,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.publicProject,
    publicProject] at actual ⊢
  convert actual using 1
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts.retain_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts.retain_record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts.joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts.joined

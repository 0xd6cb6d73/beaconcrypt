-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly
/-! Actual initial-stage query charges include the registration record even when all ordinary send/raw budgets are zero. Original allocation, writer, signing and installation continuations remain in the source tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
open RegistrationNativePlatformBoundCompiler (PublicState)
variable {n : Nat} {P E S A : Type}

def StagePrivate : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain → Prop
  | .inl _ => False
  | .inr query => IsPrivate query

instance : DecidablePred (StagePrivate (n := n)) := fun query => by
  cases query <;> simp only [StagePrivate] <;> infer_instance

/-- The actual writer runs after one selected seal; every writer branch forwards only shared probability. -/
theorem seal_client
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run before).IsQueryBoundP IsPrivate 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall
  change ((Spec.query (.inl (.inl (.inr (.inr input)))) >>= _) : OracleComp Spec _).IsQueryBoundP _ _
  rw [isQueryBoundP_query_bind_iff]
  constructor
  · simp only [IsPrivate, not_true_eq_false, Nat.zero_lt_succ, or_true]
  · intro reply
    cases reply with
    | none => exact isQueryBoundP_pure _ _ _
    | some sealed => exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins _

/-- Actual fallible prefix preparation adds no private query and preserves the continuation allowance. -/
theorem prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Spec) RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result)
    (bounded : ∀ bytes state, ((next bytes).run state).IsQueryBoundP IsPrivate 1) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous plaintext next).run before).IsQueryBoundP IsPrivate 1 := by
  cases plaintext with
  | Single bytes => exact bounded bytes before
  | Prefixed header application =>
    change (simulateQ PqxdhServerAuthCtxAmbient.coin _ >>= _ : OracleComp Spec _).IsQueryBoundP _ _
    apply (isQueryBoundP_bind (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins _) (m := 1) ?_).mono (by omega)
    rintro ⟨reply, after⟩ _
    cases reply with
    | fail error | div => exact isQueryBoundP_pure _ _ _
    | ok optional => cases optional with
      | none => exact isQueryBoundP_pure _ _ _
      | some bytes => exact bounded bytes after

/-- The complete literal initial record has one private call, including failed allocation and failed native writing. -/
theorem record
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before).IsQueryBoundP IsPrivate 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
  cases RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok reply => cases reply with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok post =>
      apply prepare
      intro plaintext state
      exact seal_client writer post placeholder _ state

/-- Literal restricted native effects contain no initial selected-private request. -/
theorem effects (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query).IsQueryBoundP StagePrivate 0 := by
  rcases query with (coin | capability) | coin
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      isQueryBoundP_query_iff, StagePrivate, false_implies]
  · cases capability <;>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        PqxdhServerAuthCtxAmbient.hash, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
        simulateQ_spec_query, isQueryBoundP_query_iff, StagePrivate, IsPrivate, false_implies]
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      PqxdhServerAuthCtxAmbient.coin, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      simulateQ_spec_query, isQueryBoundP_query_iff, StagePrivate, IsPrivate, false_implies]

/-- Every adaptive original restricted effect program is public-only, retaining its literal probabilistic branches. -/
theorem lower (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A) (before : S) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work).run before).IsQueryBoundP StagePrivate 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ (work.run before) 0 (isQueryBoundP_false _ 0)
  intro query
  exact effects query

/-- Embedding the selected component preserves the actual private-call budget exactly. -/
theorem ctx_program (work : OracleComp Spec A) (budget : Nat) (bounded : work.IsQueryBoundP IsPrivate budget) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (n := n)) work).IsQueryBoundP StagePrivate budget := by
  apply RawCtxSourceOpen.simulate_bound _ IsPrivate _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
    isQueryBoundP_query_iff, StagePrivate]
  by_cases hit : IsPrivate query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

private theorem publish
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (completed : RustM RegistrationServerRecordExecutor.Result) (before : PublicState P) :
    ((RegistrationNativePlatformServerPublication.continueResult completed fun response =>
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign writer)
          (RegistrationNativePlatformPublicationCompiler.program response))).run before).IsQueryBoundP (StagePrivate (n := n)) 0 := by
  cases completed with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok value => cases value with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok response => exact lower _ before

private theorem install (control : pqxdh.ServerState) (slot : PqxdhRecordLiftInterface.Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world
      (RegistrationHiddenInstall.after control slot published)).IsQueryBoundP StagePrivate 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world,
    isQueryBoundP_query_iff, StagePrivate, false_implies]

/-- One complete selected initial publication and installation makes at most one private call, independently of every ordinary record count. -/
theorem selected
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (placeholder : ratchet.RatchetMaterial) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
      control initial reference placeholder).run before).IsQueryBoundP StagePrivate 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected
  simp only [StateT.run_bind]
  apply (isQueryBoundP_bind (ctx_program _ 1 (record _ _ _ _ _ _ before)) (m := 0) ?_).mono (by omega)
  rintro ⟨optional, after⟩ _
  cases optional with
  | none => exact isQueryBoundP_pure _ _ _
  | some completed =>
    simp only [StateT.run_bind]
    apply (isQueryBoundP_bind (publish source sign writer completed after) (m := 0) ?_).mono (by omega)
    rintro ⟨published, current⟩ _
    simpa only [StateT.run_lift, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using install control reference.slot published

variable [primitive : AdapterSealPrimitive.Operations]

/-- Known and nonselected branches keep their literal source bodies; only the selected reference can consume the one private initial-record allowance. -/
theorem branch
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice).run before).IsQueryBoundP StagePrivate 1 := by
  cases choice with
  | known output =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known, StateT.run_map, isQueryBoundP_map_iff]
    exact (lower _ before).mono (by omega)
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left same] using
        selected source allocation helper sign writer control initial reference placeholder before
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other, StateT.run_map, isQueryBoundP_map_iff]
      exact (lower _ before).mono (by omega)

/-- The separate private nonce-stop coordinate adds no query and retains the complete one-call charge across every native outcome. -/
theorem dispatch
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice).run before).IsQueryBoundP StagePrivate 1 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, StateT.run, isQueryBoundP_map_iff] using
    branch source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice before.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.seal_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.seal_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.branch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.dispatch

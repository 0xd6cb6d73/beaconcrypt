-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash
/-! The selected initial record delegates its sole seal to the selected component; source writer randomness adds no explicit public hash. Its remaining actual signing and publication continuation has the original three-hash allowance, while all installation refusals and failures remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open AdaptiveCtxDynamicKnownBounds (HashRoute)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash (StageHash)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
open RegistrationNativePlatformBoundCompiler (PublicState)
variable {n : Nat} {P E S A : Type}

/-- The selected seal and every actual source writer branch add no explicit public hash. -/
theorem seal_client
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run before).IsQueryBoundP HashRoute 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall
  change ((Spec.query (.inl (.inl (.inr (.inr input)))) >>= _) : OracleComp Spec _).IsQueryBoundP _ _
  rw [isQueryBoundP_query_bind_iff]
  constructor
  · simp only [HashRoute, AdaptiveCtxQueryBounds.SourceHash, not_false_eq_true, true_or]
  · intro reply
    cases reply with
    | none => exact isQueryBoundP_pure _ _ _
    | some sealed => exact (PqxdhServerAuthCtxAmbient.coin_other _).1

/-- Actual fallible prefix preparation adds no public hash and preserves the continuation allowance. -/
theorem prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Spec) RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result)
    (bounded : ∀ bytes state, ((next bytes).run state).IsQueryBoundP HashRoute 0) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous plaintext next).run before).IsQueryBoundP HashRoute 0 := by
  cases plaintext with
  | Single bytes => exact bounded bytes before
  | Prefixed header application =>
    change (simulateQ PqxdhServerAuthCtxAmbient.coin _ >>= _ : OracleComp Spec _).IsQueryBoundP _ _
    apply (isQueryBoundP_bind ((PqxdhServerAuthCtxAmbient.coin_other _).1) (m := 0) ?_).mono (by omega)
    rintro ⟨reply, after⟩ _
    cases reply with
    | fail error | div => exact isQueryBoundP_pure _ _ _
    | ok optional => cases optional with
      | none => exact isQueryBoundP_pure _ _ _
      | some bytes => exact bounded bytes after

/-- The complete literal initial record has zero explicit public hashes, including failed allocation and failed native writing. -/
theorem record
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before).IsQueryBoundP HashRoute 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
  cases RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok reply => cases reply with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok post =>
      apply prepare
      intro plaintext state
      exact seal_client writer post placeholder _ state

/-- The literal selected-component embedding preserves its explicit public hash count. -/
theorem ctx_program (work : OracleComp Spec A) (budget : Nat) (bounded : work.IsQueryBoundP HashRoute budget) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (n := n)) work).IsQueryBoundP StageHash budget := by
  apply RawCtxSourceOpen.simulate_bound _ HashRoute _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
    isQueryBoundP_query_iff, StageHash]
  by_cases hit : HashRoute query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (qSign : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)

include signing

/-- The actual response signing, encoding and publication continuation contributes at most three public hash leaves. -/
theorem publish (completed : RustM RegistrationServerRecordExecutor.Result) (before : PublicState P) :
    ((RegistrationNativePlatformServerPublication.continueResult completed fun response =>
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign writer)
          (RegistrationNativePlatformPublicationCompiler.program response))).run before).IsQueryBoundP (StageHash (n := n)) 3 := by
  cases completed with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok value => cases value with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok response =>
      apply RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.lower
      simpa [RegistrationNativePublicationCosts.hashCost, RegistrationNativePrimitiveCosts.coinCost] using
        RegistrationNativePlatformNativeBuildBills.publication_bound source sign qSign signing writer .hash response before

omit signing in
/-- Every actual hidden installer branch adds zero hashes, retaining all owner and occupancy effects. -/
theorem install (control : pqxdh.ServerState) (slot : PqxdhRecordLiftInterface.Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world
      (RegistrationHiddenInstall.after control slot published)).IsQueryBoundP StageHash 0 := by
  apply RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.environment
  exact RegistrationNativeBuildCosts.hidden_after_bound control slot published .hash

/-- The complete selected initial record, source writer, response publication and installer have the actual three-hash allowance. -/
theorem selected (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (placeholder : ratchet.RatchetMaterial) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
      control initial reference placeholder).run before).IsQueryBoundP StageHash 3 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected
  simp only [StateT.run_bind]
  apply (isQueryBoundP_bind (ctx_program _ 0 (record _ _ _ _ _ _ before)) (m := 3) ?_).mono (by omega)
  rintro ⟨optional, after⟩ _
  cases optional with
  | none => exact isQueryBoundP_pure _ _ _
  | some completed =>
    simp only [StateT.run_bind]
    apply (isQueryBoundP_bind (publish source sign writer qSign signing completed after) (m := 0) ?_).mono (by omega)
    rintro ⟨published, current⟩ _
    simpa only [StateT.run_lift, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using install control reference.slot published

variable [primitive : AdapterSealPrimitive.Operations]

omit signing in
/-- Every actual initial material choice has at most four source public hash calls. -/
theorem branch
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (qSign : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice).run before).IsQueryBoundP StageHash 4 := by
  cases choice with
  | known output =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known, StateT.run_map, isQueryBoundP_map_iff]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.known source view failure allocation erased helper sign writer qSign signing control initial output before
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left same] using
        (selected source allocation helper sign writer qSign signing control initial reference placeholder before).mono (by decide : 3 ≤ 4)
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other, StateT.run_map, isQueryBoundP_map_iff]
      exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.other source view failure allocation erased helper sign writer qSign signing control initial reference (knownKeys reference.slot.val) before

omit signing in
/-- The private nonce-stop coordinate adds no query and preserves the four-hash bound on every native outcome. -/
theorem dispatch
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (qSign : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice).run before).IsQueryBoundP StageHash 4 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, StateT.run, isQueryBoundP_map_iff] using
    branch source view failure allocation erased helper sign writer qSign signing selectedSlot knownKeys control initial placeholder choice before.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.seal_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.seal_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.publish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.publish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.branch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.dispatch

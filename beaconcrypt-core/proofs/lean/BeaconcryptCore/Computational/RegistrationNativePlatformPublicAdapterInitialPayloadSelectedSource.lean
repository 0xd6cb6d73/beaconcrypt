-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal
/-! The ordinary selected-key client interprets the actual current source AEAD/hash/writer suffix. Only component histories are erased; the exact Rust outcome, source platform state and shared commitment cache remain. This is local source correspondence before the separately bounded nonce stop, not a global material-distribution assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {P A :Type}

/-- Original writer effects preserve the same component-owned commitment cache. -/
def platform (work :StateT P ProbComp A) :StateT (P×CtxRO.QueryCache) ProbComp A :=fun before=>
  (fun result=>(result.1,result.2,before.2)) <$>work.run before.1

noncomputable def hash :QueryImpl CtxRO (StateT (P×CtxRO.QueryCache) ProbComp) :=fun query before=>
  (fun result=>(result.1,before.1,result.2)) <$>(ctxRandomOracle query).run before.2

private theorem pure_apply {S A :Type} {m :Type→Type} [Monad m] (value :A) (before :S) :
    (pure value :StateT S m A) before=pure (value,before):=rfl
private theorem bind_apply {S A B :Type} {m :Type→Type} [Monad m]
    (work :StateT S m A) (next :A→StateT S m B) (before :S) :
    (work >>=next) before=(do let result←work before;next result.1 result.2):=rfl

/-- Every current writer branch commutes with retaining the existing cache, including outer failure/divergence and inner refusal. -/
theorem fromRecord_platform
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (sealed :CtxRomRecord) :
    fromRecord (fun request=>platform (writer request)) pending sealed=platform (fromRecord writer pending sealed) :=by
  funext before
  unfold fromRecord
  cases converted:RegistrationRecordPrimitives.sealedBytes (some (sealed.body,sealed.tag)) with
  | none=>
    simp only [platform,StateT.run]
    simp only [pure_apply,map_pure]
  | some pair=>
    unfold RegistrationNativePlatformServerRecord.fromWrite
    cases requested:registration.ServerRecordWrite.request
      ⟨pending.state,⟨pending.pending.seal,pair.1,pair.2,RegistrationAuthenticationShared.digestArray sealed.commit⟩⟩ with
    | fail error=>
      simp only [RegistrationNativePlatformServerRecord.continueWith,requested,platform,StateT.run]
      simp only [pure_apply,map_pure]
    | div=>
      simp only [RegistrationNativePlatformServerRecord.continueWith,requested,platform,StateT.run]
      simp only [pure_apply,map_pure]
    | ok request=>
      simp only [RegistrationNativePlatformServerRecord.continueWith,requested,platform,StateT.run]
      simp only [bind_apply,pure_apply,map_bind,map_pure]
      simp only [platform,StateT.run,bind_map_left]

/-- Typed source CTX queries use exactly the same cache while source P is retained. -/
theorem hash_program (work :OracleComp CtxRO A) (before :P×CtxRO.QueryCache) :
    (simulateQ hash work).run before=(fun result=>(result.1,before.1,result.2)) <$>
      (simulateQ ctxRandomOracle work).run before.2 :=by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value=>simp only [simulateQ_pure,StateT.run_pure,map_pure]
  | query_bind query next ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    simp only [hash,StateT.run,bind_map_left,map_bind]
    apply bind_congr
    intro result
    exact ih result.1 (before.1,result.2)

variable [primitive :AdapterSealPrimitive.Operations]

/-- Literal current source detached AEAD, mutable commitment and stateful writer suffix. -/
noncomputable def sourceSuffix (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure :primitive.Error)
    (erased :commitment.CommitmentTranscript)
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (plaintext :Slice U8) :
    StateT (P×CtxRO.QueryCache) ProbComp (RustM RegistrationServerRecordExecutor.Result) :=do
  let result←RegistrationNativePlatformPublicAdapterInitialPayloadSeal.encrypt source failure
    pending.pending.seal.material.key.bytes pending.pending.seal.material.nonce.bytes plaintext
    pending.pending.seal.context.associated_data
  RegistrationNativePlatformServerRecord.continueResult (do let reply←result;pending.resume reply)
    (RegistrationNativePlatformCommitment.fromCommitment
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
      (fun request=>platform (writer request)))

/-- The key-free ordinary CTX client implements the actual current source suffix, preserving exact Rust/P/cache results before the explicit nonce stop. -/
theorem client_source (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure :primitive.Error)
    (read :RawCtxReceive.FrameDecoder) (erased :commitment.CommitmentTranscript)
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (plaintext :Slice U8) (placeholder :ratchet.RatchetMaterial)
    (previous :P) (before :SourceState)
    (fresh :RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending∉before.selected.1.usedNonces)
    (fits :(RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base source pending plaintext).1.length≤Usize.max) :
    (fun result=>(result.1.1,result.1.2,result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending))
        ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer (Post.ofPending pending) placeholder
          ⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending,
            RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending,TranscriptAuthParts.absSlice plaintext⟩).run previous)).run before=
      (fun result=>(some result.1,result.2)) <$>
        (sourceSuffix source failure erased writer pending plaintext).run (previous,before.cache) :=by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_fresh source _ read writer _ placeholder _ previous before fresh]
  unfold sourceSuffix
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.plaintext_ctx source failure hash erased
    (fun request=>platform (writer request)) pending plaintext fits]
  rw [StateT.run_bind,hash_program]
  simp only [map_bind,bind_map_left,map_pure]
  apply bind_congr
  intro sealed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post,
    fromRecord_platform]
  simp only [platform,StateT.run,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.fromRecord_platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.fromRecord_platform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.client_source

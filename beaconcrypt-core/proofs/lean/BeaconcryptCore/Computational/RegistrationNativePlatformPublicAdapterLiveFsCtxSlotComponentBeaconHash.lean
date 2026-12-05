-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningMarkers

/-! The actual Beacon commitment callback keeps its original pre-call marker and invokes the original current-only native mask after the one charged World hash. The compiled compound payload callback retains that exact mask boundary, every permanent receipt/provider/root coordinate and all CTX state. Base opening is pure, so this boundary introduces no extra Get/Put, sampler or Server primitive charge. Complete Finish control and reached metadata merge remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem restrict_world_map {n : Nat} {KemSK A : Type}
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (post : (PqxdhRecordLiftInterface.EnvEffects n).Range query → A)
    (quiet : (post <$> (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl query)) :
      OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) _)).AllQueriesSatisfy
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
      (post <$> (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl query)) :
        OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) _)) quiet =
      post <$> (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query query) :
        OracleComp (PqxdhRecordLiftInterface.EnvEffects n) _) := by
  simp only [← bind_pure_comp]
  rfl

private theorem beacon_state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (post : A → B) (work : StateT S m A) (before : S) :
    (post <$> work) before = (fun result => (post result.1, result.2)) <$> work before := by
  change (post <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- The original commitment callback records its hash marker before the exact actual World query, preserving all local owners and metadata. -/
theorem record_hash_run {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK Auxiliary : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (transcript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.record (n := n) setup wire (.hash transcript)).run owners).run environment) =
      (fun digest => ((core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest), owners),
        { environment with recordRequests := environment.recordRequests ++ [.hash] })) <$>
        (RegistrationNativeBeaconFrontend.Trusted n KemSK).query
          (.inl (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes
            (.Single (Std.Array.to_slice transcript.bytes)))))) := by
  rw [RegistrationNativeRecordJournal.record_eq]
  rfl

/-- The literal observed Beacon hash applies exactly the original post-query current mask and preserves the full reached persistent state and local pre-marker. -/
theorem beacon_hash_run {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (transcript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH setup wire (.hash transcript)).run
      owners).run environment).run before) =
      (fun result => (((core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1), owners),
        { environment with recordRequests := environment.recordRequests ++ [.hash] }), result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH
                (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes
                  (.Single (Std.Array.to_slice transcript.bytes))))))))).run before := by
  have recorded := record_hash_run (n := n) (source := source) setup wire transcript owners environment
  dsimp only [StateT.run] at recorded
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH, StateT.run, recorded]
  simp only [OracleComp.liftM_map]
  erw [restrict_world_map]
  simp only [simulateQ_map, simulateQ_spec_query, beacon_state_map_apply]

private def maskOpeningWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def maskSourceOpeningWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

private theorem mask_opening_word_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (maskOpeningWord before) = maskSourceOpeningWord (projectState key cache before) := rfl

private theorem native_finish_opening_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH work).run before =
      (fun result => (result.1, maskSourceOpeningWord result.2)) <$> work.run before := rfl

private theorem mask_source_opening_cache {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (maskSourceOpeningWord before).1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := rfl

/-- The compiled compound callback applies exactly the original current-only post-hash mask and retains its optional Slice output. -/
noncomputable def payloadMaskedWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) :
    ServiceM n source P KemSK (core.option.Option (Slice U8)) :=
  finishNative (payloadAbiWord material prepared payload context)

/-- The original post-callback mask changes only the reached current Native and retains complete CTX and every historical/provider/root coordinate. -/
theorem payload_masked_word_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext)
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadMaskedWord material prepared payload context).run before))).run (next, ctx) =
      (fun result => ((result.1.1, maskOpeningWord result.1.2), result.2)) <$>
        (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
          (simulateQ (evaluateCells kdf world stop direction ordinal)
            ((payloadAbiWord material prepared payload context).run before))).run (next, ctx) := by
  simp only [payloadMaskedWord, finishNative, StateT.run, simulateQ_map, beacon_state_map_apply]
  rfl

/-- Exact component interpretation retains the complete original masked Word and all CTX histories at the same one-hash callback. -/
theorem payload_masked_word_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before) :
    let input := payloadInput material prepared payload context
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)
    let canonical := AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next material ctx)
    let target := RawCtxCanonicalOpening.selectedTarget native (RawCtxNativeFramePrelude.contextSlices context)
      (payload_parsed payload ad sender context admitted) (payload_width material prepared payload context)
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((payloadMaskedWord material prepared payload context).run before))).run (next, ctx) =
      (fun result => ((RegistrationAuthenticationShared.openedBytes result.1, result.2), (Material.nextAfterOpening next input,
        RawCtxSelectedMessageOpening.retain next material ctx
          (RawCtxCanonicalOpening.afterOpening canonical target result.2.1.1.server.world.world.primitive.2)))) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
            (nativePayloadWord crypto native (RawCtxNativeFramePrelude.contextSlices context))).run
            (projectState key ctx.cache before)) := by
  dsimp only
  have raw := congrArg
    (fun work => (fun result => ((result.1.1, maskSourceOpeningWord result.1.2), result.2)) <$> work)
    (payload_abi_word_source key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
      before next ctx held)
  rw [payload_masked_word_run]
  simpa only [Functor.map_map, mask_opening_word_source, native_finish_opening_run, simulateQ_map,
    mask_source_opening_cache] using raw

/-- Actual supported payload work derives its complete post-prefix through the original current-only mask. -/
theorem payload_masked_word_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : (core.option.Option (Slice U8) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadMaskedWord material prepared payload context).run before))).run (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  rw [payload_masked_word_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact BuildPreservation.mask_word_prefix key raw.2 raw.1.2
    (payload_abi_word_prefix key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
      before next ctx held raw reached)

/-- The original current-only mask retains the same exact digest evidence and complete conditional local marker source/locality. -/
theorem payload_masked_env_on_support {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (environment : Env) (before : State n source P KemSK) (next : Nat)
    (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.cache)
    (held : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (core.option.Option (Slice U8) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadMaskedWord material prepared payload context).run before))).run (next, ctx))) :
    ∃ digest, result.2.2.cache (payloadAddress material prepared context key) = some digest ∧
      projectEnv key result.2.2.cache (afterPayloadEnv environment material prepared context) =
        { projectEnv key ctx.cache environment with recordRequests :=
          (projectEnv key ctx.cache environment).recordRequests ++ [.hash] ++
            (if digest.toList = absBytes context.commitment then [.openAead] else []) } ∧
      Cache.SourceLocal key result.1.2.1.1.server.world.world.primitive.2
        (afterPayloadEnv environment material prepared context).recordRequests := by
  rw [payload_masked_word_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact after_payload_env_on_support key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
    environment before next ctx domain held raw reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_hash_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_hash_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_hash_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_hash_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMaskedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMaskedWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_env_on_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_env_on_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_hash_run includes [
  BeaconcryptCore.Computational.RegistrationNativeRecordJournal.record_eq]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_hash_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_hash_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMaskedWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAbiWord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMaskedWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_env_on_support includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_on_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMaskedWord excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveH]

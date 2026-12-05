-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningCompletion

/-! The concrete first-opening suffix runs one literal component payload call in the actual nested Beacon local/observed/Word carrier. Its runtime receives only the public root-reference completion, both opaque chains and Slot material. Original optional completion and passive marker metadata retain every reached state; no selected key, runtime verdict flag or extra oracle operation is introduced. The local source law retains the complete original continuation and full CTX using the same actual cached digest; actual controller admission, initialized prefixes and the final client join remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Original local owners, complete metadata and observed Word retain their exact nested state association. -/
abbrev BeaconM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  StateT (RegistrationNativeBeaconFrontend.State source) (StateT Env
    (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec)))

/-- The actual entered Future suffix consumes its literal payload call once and returns original optional completion over the reached full Word and local metadata. -/
noncomputable def payloadSuffix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext) :
    BeaconM n source P KemSK (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :=
  fun owners environment before =>
    (fun result => (((completed (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) result.1, owners),
      afterPayloadEnv environment material 1#u64 context), (before.1, result.2))) <$>
        (payloadMaskedWord material 1#u64 ready.applicationCiphertext context).run before.2

/-- One exact component interpretation retains all local owners/metadata, observations, complete Word and complete CTX under the literal suffix tuple. -/
theorem payload_suffix_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((payloadSuffix ready send receive next material context).run owners).run environment).run before))).run ctx =
      (fun result => ((((completed (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) result.1.1, owners),
          afterPayloadEnv environment material 1#u64 context), (before.1, result.1.2)), result.2)) <$>
        (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
          (simulateQ (evaluateCells kdf world stop direction ordinal)
            ((payloadMaskedWord material 1#u64 ready.applicationCiphertext context).run before.2))).run ctx := by
  simp only [payloadSuffix, StateT.run, simulateQ_map]
  exact StateT.run_map _ _ _

/-- The actual compiled suffix derives its complete reached prefix and local marker locality internally from the incoming local fields. -/
theorem payload_suffix_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((payloadSuffix ready send receive next material context).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [payload_suffix_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  rcases ctx with ⟨index, state⟩
  refine ⟨payload_masked_word_prefix key material 1#u64 ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id context admitted crypto kdf world stop direction ordinal
      before.2 index state held raw reached, ?_⟩
  exact (payload_masked_env_on_support key material 1#u64 ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id context admitted crypto kdf world stop direction ordinal
      environment before.2 index state held.1 localMarkers raw reached).choose_spec.2.2

private theorem opening_retain_cache (index : Nat) (material : RawCtxSelectedMessageKey.Slot)
    (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (canonical : AdaptiveCtxCanonical.CanonicalState)
    (target : CtxUnclaimedAcceptance.Target) (cache : CtxRO.QueryCache) :
    (RawCtxSelectedMessageOpening.retain index material ctx
      (RawCtxCanonicalOpening.afterOpening canonical target cache)).cache = cache := by
  cases material <;> rfl

private theorem mask_native_cache {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (native : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH n source P) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH native).server.world.world.primitive.2 =
      native.server.world.world.primitive.2 := rfl

private theorem opened_bytes_ite (condition : Prop) [Decidable condition] (value : Option Pqxdh.Bytes) :
    RegistrationAuthenticationShared.openedBytes (if condition then value else none) =
      (if condition then RegistrationAuthenticationShared.openedBytes value else .None) := by
  split <;> rfl

private theorem native_hash_core_run {n : Nat} (bytes : Pqxdh.Bytes)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    simulateQ (CellService.impl kdf world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.hash bytes))).run before) =
      (fun result => (result.1, { before with primitive :=
        ({ before.primitive.1 with
          uniform := before.primitive.1.uniform + Known.hashBill bytes before.primitive.2
          effects := Function.update before.primitive.1.effects PqxdhRecordLiftInterface.EffectKind.hash
            (before.primitive.1.effects .hash + 1) }, result.2) })) <$>
        (ctxRandomOracle ((), bytes)).run before.primitive.2 := by
  have counted := Known.counted_hash_source bytes before.primitive.2 before.primitive.1.uniform
  dsimp only [StateT.run] at counted
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH, StateT.run,
    simulateQ_map, original_coins_source, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH,
    PqxdhRecordLiftInterface.effectKind, bind_pure_comp, Functor.map_map]
  rw [counted]
  simp only [Functor.map_map]

/-- The compiled observed compound suffix restores the complete original native continuation and full CTX state, deriving its transcript and conditional marker evidence internally. -/
theorem payload_suffix_source {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (key : CtxKey) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (index : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (index, ctx) before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    let input := payloadInput material 1#u64 ready.applicationCiphertext context
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)
    let canonical := AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry index material ctx)
    let target := RawCtxCanonicalOpening.selectedTarget native (RawCtxNativeFramePrelude.contextSlices context)
      (payload_parsed ready.applicationCiphertext ready.binding.associated_data ready.candidate.server_binding.identity_key_id
        context admitted) (payload_width material 1#u64 ready.applicationCiphertext context)
    (fun result => ((((RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
        (mapCompleted (projectKernel key)) result.1.1.1.1, result.1.1.1.2),
      projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((payloadSuffix ready send receive next material context).run owners).run environment).run before))).run (index, ctx) =
      (fun result => (result, (Material.nextAfterOpening index input,
        RawCtxSelectedMessageOpening.retain index material ctx
          (RawCtxCanonicalOpening.afterOpening canonical target result.2.2.1.1.server.world.world.primitive.2)))) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingTranscriptH
              (PqxdhServerAuthBeaconFirstOpening.opening send receive next (RawCtxSelectedMessageKey.interpret key material) context)
              (RawCtxSelectedMessageKey.interpret key material)) fun transcript =>
              simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH setup wire)
                (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program
                  (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
                  (PqxdhServerAuthBeaconFirstOpening.opening send receive next (RawCtxSelectedMessageKey.interpret key material) context)
                  transcript)).run owners).run (projectEnv key ctx.cache environment)).run
                    (before.1, projectState key ctx.cache before.2)) := by
  dsimp only
  obtain ⟨transcript, built, address⟩ := first_transcript_source key send receive next material ready.applicationCiphertext context
  rw [built]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH]
  have core := payload_masked_word_source key material 1#u64 ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id context admitted setup.source.crypto setup.source world stop direction ordinal
      before.2 index ctx held
  dsimp only at core
  have enriched := congrArg
    (fun work => (fun result =>
      ((((RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
          (PqxdhServerAuthBeaconFirstOpening.opening send receive next (RawCtxSelectedMessageKey.interpret key material) context)
          result.1.1, owners),
        projectEnv key result.2.2.cache (afterPayloadEnv environment material 1#u64 context)),
        (before.1, result.1.2)), result.2)) <$> work) core
  calc
    _ = _ := by
      simpa only [payload_suffix_run, Functor.map_map, first_completed_source] using enriched
    _ = _ := by
      have original := first_commitment_run (n := n) (source := source) (P := P) setup wire
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
        send receive next (RawCtxSelectedMessageKey.interpret key material) context transcript owners
        (projectEnv key ctx.cache environment) (before.1, projectState key ctx.cache before.2)
      dsimp only [StateT.run] at original
      simp only [StateT.run, original, simulateQ_map, Functor.map_map, ← first_completed_source]
      let sourceInput := RawCtxInterpretedArguments.toOpenInput
        (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
          (payloadInput material 1#u64 ready.applicationCiphertext context))
      have completeCore := native_payload_core_run setup.source.crypto sourceInput
        (RawCtxNativeFramePrelude.contextSlices context) setup.source world stop
        (projectState key ctx.cache before.2).1.1.server.world.world
      have completeHash := native_hash_core_run
        (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes (.Single (Std.Array.to_slice transcript.bytes)))
        setup.source world stop (projectState key ctx.cache before.2).1.1.server.world.world
      dsimp only [StateT.run, sourceInput] at completeCore
      dsimp only [StateT.run] at completeHash
      have transcriptBytes : BeaconcryptCore.Refinement.RegistrationInputs.hashBytes
          (.Single (Std.Array.to_slice transcript.bytes)) = (payloadAddress material 1#u64 context key).2 := by
        change absBytes transcript.bytes = _
        exact address
      have exactAddress := payload_address_source key material 1#u64 ready.applicationCiphertext context
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH, nativePayloadWord,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
        StateT.run, simulateQ_map, Functor.map_map, completeCore, completeHash]
      let queryAt : Pqxdh.Bytes → ProbComp (CtxDigest × CtxRO.QueryCache) :=
        fun bytes => (ctxRandomOracle ((), bytes)).run
          (projectState key ctx.cache before.2).1.1.server.world.world.primitive.2
      have sameCoreQuery := congrArg queryAt exactAddress
      have sameTranscriptQuery := congrArg queryAt transcriptBytes
      dsimp only [queryAt, StateT.run] at sameCoreQuery sameTranscriptQuery
      simp only [exactAddress, transcriptBytes, sameCoreQuery, sameTranscriptQuery]
      have oldCache : (projectState key ctx.cache before.2).1.1.server.world.world.primitive.2 = ctx.cache :=
        Cache.restrict_current key _ _ held.1
      rw [oldCache]
      simp only [← bind_pure_comp]
      apply OracleComp.bind_congr_of_forall_mem_support
      intro raw supported
      clear core enriched original completeCore completeHash sameCoreQuery sameTranscriptQuery
      have cached := MldsaSharedAuthentication.query_cached
        (payloadAddress material 1#u64 context key).2 ctx.cache raw supported
      have environmentSource := after_payload_env_source key before.2.1.1.server.world.world.primitive.2
        environment material 1#u64 context ctx.cache raw.2 raw.1 held.1 cached.1 localMarkers cached.2
      simp only [opening_retain_cache, mask_native_cache, environmentSource]
      simp only [RawCtxNativeFramePrelude.contextSlices]
      erw [opened_bytes_ite]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.BeaconM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.BeaconM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadSuffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadSuffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadSuffix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMaskedWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.afterPayloadEnv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadSuffix excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadSuffix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_env_on_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_masked_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_transcript_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_commitment_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_source includes [
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_source includes [
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source]

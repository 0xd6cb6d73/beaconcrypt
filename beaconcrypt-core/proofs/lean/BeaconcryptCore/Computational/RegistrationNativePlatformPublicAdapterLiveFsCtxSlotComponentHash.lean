-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotResponseHash

/-! Actual public and response hashing use the same one shared random-oracle query in component mode. Same-query support derives the reached domain and complete historical cache frame internally; original uniform offsets, precharges, passive markers, providers and root cache are retained. Incoming local prefix facts are initialized and preserved by the compiler, without a caller whole-body or poststate promise. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- The actual complete World hash and its entire selected/known CTX state share one original sampler. -/
theorem public_hash_source {n : Nat}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.primitive.2 ctx.2.cache) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((publicHash bytes).run before))).run ctx =
    (fun result => (result, (ctx.1, Known.afterHash bytes ctx.2 result.2.primitive.2))) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH (.hash bytes)).run
          (projectRecord key ctx.2.cache before)) := by
  have current := Cache.restrict_current key before.primitive.2 ctx.2.cache domain
  simp only [publicHash, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx, original_coins_source,
    Functor.map_map, state_map_apply]
  have hashed := hash_source decode ctxCrypto key bytes ctx
  dsimp only [StateT.run] at hashed
  rw [hashed]
  have counted := Known.counted_hash_source bytes ctx.2.cache
    (projectRecord key ctx.2.cache before).primitive.1.uniform
  dsimp only [StateT.run] at counted
  simp only [projectRecord, current] at counted ⊢
  rw [counted]
  simp only [Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro result supported
  have restored := after_public_hash_source key ctx.2.cache bytes before domain result supported
  simp only [projectRecord, current] at restored
  simp only [Known.afterHash, restored]

/-- One original hash sampler retains full current/past Native states, provider, root cache and all CTX histories. -/
theorem hash_word_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.2.cache)
    (present : StateCaches key ctx.2.cache before)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((hashWord bytes).run before))).run ctx =
    (fun result => (result, (ctx.1, Known.afterHash bytes ctx.2 result.2.1.1.server.world.world.primitive.2))) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH (.hash bytes))).run
            (projectState key ctx.2.cache before)) := by
  have current := Cache.restrict_current key before.1.1.server.world.world.primitive.2 ctx.2.cache domain
  rw [hashWord, world_work_run, source_world_work_run]
  simp only [publicHash,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx, original_coins_source,
    Functor.map_map, state_map_apply]
  have hashed := hash_source decode ctxCrypto key bytes ctx
  dsimp only [StateT.run] at hashed
  rw [hashed]
  have counted := Known.counted_hash_source bytes ctx.2.cache
    (projectRecord key ctx.2.cache before.1.1.server.world.world).primitive.1.uniform
  dsimp only [StateT.run] at counted
  simp only [projectRecord, current] at counted
  simp only [projectState, projectWord, projectNative, projectEnvironment, projectRecord, current]
  rw [counted]
  simp only [Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro result supported
  have extension := (MldsaSharedAuthentication.query_cached bytes ctx.2.cache result supported).1
  have newer := public_hash_domain key before.1.1.server.world.world.primitive.2 ctx.2.cache bytes domain result supported
  have frame := replace_record_source key ctx.2.cache result.2
    (afterPublicHash bytes before.1.1.server.world.world) before domain newer present extension markers
  rw [after_public_hash_source key ctx.2.cache bytes before.1.1.server.world.world domain result supported] at frame
  simp only [projectState, projectWord, projectNative, projectEnvironment, projectRecord, current,
    replaceSourceRecord] at frame
  simpa only [Known.afterHash, replaceSourceRecord] using congrArg (fun next => pure ((result.1, next),
    (ctx.1, Known.afterHash bytes ctx.2 result.2))) frame

/-- The actual Word hash keeps its full reply, current World update and complete reached CTX state. -/
theorem hash_word_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((hashWord bytes).run before))).run ctx =
      (fun result => ((result.1, replaceRecord (afterPublicHash bytes before.1.1.server.world.world) before),
        (ctx.1, Known.afterHash bytes ctx.2 result.2))) <$>
          (ctxRandomOracle ((), bytes)).run ctx.2.cache := by
  rw [hashWord, world_work_run]
  simp only [publicHash, StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    state_map_apply, Functor.map_map]
  have hashed := hash_source decode ctxCrypto key bytes ctx
  dsimp only [StateT.run] at hashed
  rw [hashed]
  simp only [Functor.map_map]

/-- Every actual supported Word hash preserves exact cache, complete old snapshots and original private-coordinate locality. -/
theorem hash_word_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (CtxDigest × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((hashWord bytes).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [hash_word_run] at supported
  simp only [support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  rcases held with ⟨domain, present, native, untouched⟩
  have newer := public_hash_domain key before.1.1.server.world.world.primitive.2 ctx.2.cache bytes domain raw reached
  have extension := (MldsaSharedAuthentication.query_cached bytes ctx.2.cache raw reached).1
  refine ⟨newer, ⟨Cache.domain_present key _ _ newer, ?_⟩,
    replace_hash_native_local key bytes before native, ?_⟩
  · intro entry member
    exact Cache.present_mono key _ ctx.2.cache raw.2 (present.2 entry member) extension
  · intro index above
    exact untouched index above

private theorem response_hash_run (bytes : Pqxdh.Bytes) (before : State n source P KemSK) :
    (responseHash bytes).run before =
      (hashWord bytes).run (replaceRecord
        (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before) := by
  rw [responseHash, hashWord, world_work_run, world_work_run]
  rfl

private theorem source_response_hash_run (bytes : Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.hash bytes)))).run before =
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH (.hash bytes))).run
      (replaceSourceRecord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH
        (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before) := by
  rw [source_world_work_run, source_world_work_run]
  rfl

private theorem charge_state_source (kind : EffectKind) (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : State n source P KemSK) :
    projectState key cache (replaceRecord (chargeKind kind before.1.1.server.world.world) before) =
      replaceSourceRecord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH kind
        (projectState key cache before).1.1.server.world.world) (projectState key cache before) := rfl

/-- The actual charged response hash retains full source state and the same one shared-ROM query. -/
theorem response_hash_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((responseHash bytes).run before))).run ctx =
    (fun result => (result, (ctx.1, Known.afterHash bytes ctx.2 result.2.1.1.server.world.world.primitive.2))) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.hash bytes)))).run
            (projectState key ctx.2.cache before)) := by
  rw [response_hash_run, source_response_hash_run, ← charge_state_source]
  exact hash_word_source decode ctxCrypto key crypto world stop direction ordinal bytes
    (replaceRecord (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before)
    ctx held.1 held.2.1 held.2.2.1.2

/-- Actual response hashing derives complete post-prefix facts from the same charged query's support. -/
theorem response_hash_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (CtxDigest × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((responseHash bytes).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  exact hash_word_prefix decode ctxCrypto key crypto world stop direction ordinal bytes
    (replaceRecord (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before)
    ctx (charge_state_prefix _ key before ctx held) result
    (by simpa only [response_hash_run] using supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.public_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.public_hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.public_hash_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_domain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_hash_native_local,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotWorldFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotNativeHash

/-! The actual current World hash retains the complete Word Native/provider/root-cache and every chronological root receipt together with the entire CTX state. Local cache-domain/presence/marker locality obligations are internally initialized and preserved by the actual compiler. No whole-method source certificate is an argument. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem hash_word_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- The actual hash callback commits only its complete reached current World. -/
noncomputable def hashWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (bytes : Pqxdh.Bytes) : ServiceM n source P KemSK CtxDigest := worldWork (publicHash bytes)

/-- One original hash sampler retains full current/past Native states, provider, root cache and all CTX histories. -/
theorem hash_word_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.2.cache)
    (present : StateCaches key ctx.2.cache before)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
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
    Functor.map_map, hash_word_state_map_apply]
  have hashed := Known.hash_source real decode ctxCrypto key bytes ctx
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hashWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hashWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_domain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hashWord excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

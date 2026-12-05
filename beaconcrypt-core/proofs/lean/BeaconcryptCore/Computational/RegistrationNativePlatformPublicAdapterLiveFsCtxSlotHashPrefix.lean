-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPrefix

/-! The actual Word hash preserves every internally initialized prefix component from its genuine source-query support. New-domain, old-receipt/cache, counter/marker locality and untouched-known-history facts are all derived from the same reached query. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem hash_prefix_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem hash_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((hashWord bytes).run before))).run ctx =
      (fun result => ((result.1, replaceRecord (afterPublicHash bytes before.1.1.server.world.world) before),
        (ctx.1, Known.afterHash bytes ctx.2 result.2))) <$>
          (ctxRandomOracle ((), bytes)).run ctx.2.cache := by
  rw [hashWord, world_work_run]
  simp only [publicHash, StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    hash_prefix_state_map_apply, Functor.map_map]
  have hashed := Known.hash_source real decode ctxCrypto key bytes ctx
  dsimp only [StateT.run] at hashed
  rw [hashed]
  simp only [Functor.map_map]

/-- Every actual supported Word hash preserves exact cache, complete old snapshots and original private-coordinate locality. -/
theorem hash_word_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (CtxDigest × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((hashWord bytes).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [hash_run] at supported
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_domain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_hash_native_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash_source]

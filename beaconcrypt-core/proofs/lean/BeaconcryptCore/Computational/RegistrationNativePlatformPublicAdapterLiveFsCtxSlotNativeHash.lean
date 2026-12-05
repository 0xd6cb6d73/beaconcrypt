-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordEffects

/-! The original World hash uses the literal CTX public query and retains its full counted source state. Its new symbolic domain records the actual serialized address; its private uniform coordinate reconstructs the exact pre-query hit or miss from the old cut. The local domain invariant is for internal initialized composition. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem hash_world_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- The source-only uniform bill reads only the original pre-query snapshot. -/
def afterPublicHash {n : Nat} (bytes : Pqxdh.Bytes) (before : RecordState n) : RecordState n :=
  { before with primitive := ((fun key cache =>
      let oldCache := Cache.restrict key before.primitive.2 cache
      let oldCounts := before.primitive.1 key oldCache
      { oldCounts with uniform := oldCounts.uniform + Known.hashBill bytes oldCache }),
      Cache.touch before.primitive.2 (fun _ => ((), bytes))) }

/-- The actual callback performs the original public hash once, without evaluating private source coordinates. -/
noncomputable def publicHash {n : Nat} (bytes : Pqxdh.Bytes) :
    StateT (RecordState n) (OracleComp ServiceSpec) CtxDigest := fun before => do
  let digest ← simulateQ ctxQueries (Known.hash bytes)
  pure (digest, afterPublicHash bytes before)

/-- Each supported actual hash updates the exact cache domain even for repeated or aliased inputs. -/
theorem public_hash_domain (key : CtxKey) (cut : Cache.Cut) (cache : CtxRO.QueryCache)
    (bytes : Pqxdh.Bytes) (domain : Cache.Domain key cut cache)
    (result : CtxDigest × CtxRO.QueryCache)
    (supported : result ∈ support ((ctxRandomOracle ((), bytes)).run cache)) :
    Cache.Domain key (Cache.touch cut (fun _ => ((), bytes))) result.2 := by
  cases found : cache ((), bytes) with
  | none =>
      rw [ctxRandomOracle, QueryImpl.withCaching_run_none _ found] at supported
      simp only [support_map] at supported
      obtain ⟨digest, _reached, rfl⟩ := supported
      exact Cache.domain_touch key cut cache (fun _ => ((), bytes)) digest domain
  | some digest =>
      rw [ctxRandomOracle, QueryImpl.withCaching_run_some _ found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      intro query
      by_cases same : query = ((), bytes)
      · subst query
        simp only [Cache.touch, decide_true, Bool.true_or, found, Option.isSome_some]
      · simpa only [Cache.touch, same, decide_false, Bool.false_or] using domain query

/-- Restoring a reached hash retains all record fields and the exact original uniform offset/cache. -/
theorem after_public_hash_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (bytes : Pqxdh.Bytes) (before : RecordState n)
    (domain : Cache.Domain key before.primitive.2 cache)
    (result : CtxDigest × CtxRO.QueryCache)
    (supported : result ∈ support ((ctxRandomOracle ((), bytes)).run cache)) :
    projectRecord key result.2 (afterPublicHash bytes before) =
      { projectRecord key cache before with primitive :=
        ({ (projectRecord key cache before).primitive.1 with
          uniform := (projectRecord key cache before).primitive.1.uniform + Known.hashBill bytes cache }, result.2) } := by
  have extension := (MldsaSharedAuthentication.query_cached bytes cache result supported).1
  have old := Cache.restrict_extension key before.primitive.2 cache result.2 domain extension
  have current := Cache.restrict_current key before.primitive.2 cache domain
  have newer := Cache.restrict_current key (Cache.touch before.primitive.2 (fun _ => ((), bytes))) result.2
    (public_hash_domain key before.primitive.2 cache bytes domain result supported)
  simp only [projectRecord, afterPublicHash, newer, old, current]

/-- The actual complete World hash and its entire selected/known CTX state share one original sampler. -/
theorem public_hash_source {n : Nat}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.primitive.2 ctx.2.cache) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((publicHash bytes).run before))).run ctx =
    (fun result => (result, (ctx.1, Known.afterHash bytes ctx.2 result.2.primitive.2))) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH (.hash bytes)).run
          (projectRecord key ctx.2.cache before)) := by
  have current := Cache.restrict_current key before.primitive.2 ctx.2.cache domain
  simp only [publicHash, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx, original_coins_source,
    Functor.map_map, hash_world_state_map_apply]
  have hashed := Known.hash_source real decode ctxCrypto key bytes ctx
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterPublicHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterPublicHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_domain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.public_hash_domain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

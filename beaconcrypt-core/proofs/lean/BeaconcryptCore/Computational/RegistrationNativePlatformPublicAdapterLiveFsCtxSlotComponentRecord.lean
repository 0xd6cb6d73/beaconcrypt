-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotRecordPrefix

/-! The actual returned-record seal and full Word computation run under the authorized unchecked component. Selected calls retain their actual functional seal/hash even on nonce reuse; known histories still use the internally allocated pristine entry. Same-query source support derives domains, counter/marker locality and all historical cache frames internally. No final caller source, freshness, tag or poststate condition is introduced. These are admitted raw seal/hash leaves; allocation, original marker wrappers and complete controllers compose them separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem record_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem record_pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- A known seal keeps its actual shared query, full World charge and allocated history, including key-byte aliases. -/
private theorem record_seal_world_known {n : Nat} (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (decode : RawDecoder) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World)
    (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Known.Untouched (next, ctx)) :
    (simulateQ (Component.source targetDecode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWorld decode (.known material) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto (materialKey (.known material) key)
          (materialSealInput (.known material) context plaintext))).run ctx.cache
        pure ((some result.1, afterRecordSeal (.known material) context result.1 before),
          (next + 1, Known.afterSeal ctx next (materialSealInput (.known material) context plaintext) result.1 result.2))) := by
  have sealed := known_seal_source targetDecode crypto key
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey material) decode
    (materialSealInput (.known material) context plaintext) next ctx untouched
  change (simulateQ (Component.source targetDecode crypto key) (Material.sealingCall decode (.known material) context plaintext)).run
    (next, ctx) = _ at sealed
  dsimp only [StateT.run] at sealed
  simp only [recordSealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, record_bind_apply, record_pure_apply]
  rw [sealed]
  simp only [bind_assoc, pure_bind]
  rfl

/-- An unchecked selected call retains the actual seal, original full World charge and complete selected history. -/
private theorem record_seal_world_hidden {n : Nat} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWorld decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key ⟨nonce, context, plaintext⟩)).run ctx.cache
        pure ((some result.1, afterRecordSeal (.hidden nonce) context result.1 before),
          (next, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
            ⟨nonce, context, plaintext⟩ result.1 result.2))) := by
  have sealed := hidden_seal_source decode crypto key nonce context plaintext next ctx
  dsimp only [StateT.run] at sealed
  simp only [recordSealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, record_bind_apply, record_pure_apply]
  rw [sealed]
  simp only [bind_assoc, pure_bind]

/-- The actual known-call program retains full Word and CTX histories, including equal-byte aliases. -/
theorem record_seal_word_known_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Known.Untouched (next, ctx)) :
    (simulateQ (Component.source targetDecode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWord decode (.known material) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto (materialKey (.known material) key)
          (materialSealInput (.known material) context plaintext))).run ctx.cache
        pure ((some result.1, replaceRecord
          (afterRecordSeal (.known material) context result.1 before.1.1.server.world.world) before),
          (next + 1, Known.afterSeal ctx next (materialSealInput (.known material) context plaintext) result.1 result.2))) := by
  rw [recordSealWord, world_work_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [record_seal_world_known targetDecode crypto key decode kdf world stop direction ordinal material context plaintext
    before.1.1.server.world.world next ctx untouched]
  simp only [map_bind, map_pure]

/-- The actual unchecked selected call keeps complete current/past native state together with its exact reached CTX history. -/
theorem record_seal_word_hidden_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWord decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key ⟨nonce, context, plaintext⟩)).run ctx.cache
        pure ((some result.1, replaceRecord
          (afterRecordSeal (.hidden nonce) context result.1 before.1.1.server.world.world) before),
          (next, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
            ⟨nonce, context, plaintext⟩ result.1 result.2))) := by
  rw [recordSealWord, world_work_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [record_seal_world_hidden decode crypto key kdf world stop direction ordinal nonce context plaintext
    before.1.1.server.world.world next ctx]
  simp only [map_bind, map_pure]

/-- Known material restores the literal admitted native seal/hash core with the entire original Word and every CTX history. -/
theorem record_seal_word_known_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK Reader Response : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (targetDecode : RawDecoder) (key : CtxKey) (decode : RawDecoder)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.cache)
    (present : StateCaches key ctx.cache before)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests)
    (untouched : Known.Untouched (next, ctx)) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source targetDecode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((recordSealWord decode (.known material) context plaintext).run before))).run (next, ctx) =
    (fun result => ((some result.1, result.2), (next + 1, Known.afterSeal ctx next
      (materialSealInput (.known material) context plaintext) result.1 result.2.1.1.server.world.world.primitive.2))) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (sourceSealCore setup codec (materialKey (.known material) key)
            (materialSealInput (.known material) context plaintext))).run (projectState key ctx.cache before)) := by
  rw [record_seal_word_known_run targetDecode setup.source.crypto key decode setup.source world stop direction ordinal
    material context plaintext before next ctx untouched, source_world_work_run]
  simp only [simulateQ_map]
  have worldBefore : (projectState key ctx.cache before).1.1.server.world.world =
      projectRecord key ctx.cache before.1.1.server.world.world := rfl
  rw [worldBefore, ← record_material_core_source setup codec world stop key (.known material) context plaintext
    before.1.1.server.world.world ctx.cache domain]
  simp only [bind_pure_comp, Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  have newer := record_seal_domain setup.source.crypto key (.known material) context plaintext
    before.1.1.server.world.world.primitive.2 ctx.cache domain raw supported
  have newCache : (projectRecord key raw.2
      (afterRecordSeal (.known material) context raw.1 before.1.1.server.world.world)).primitive.2 = raw.2 := by
    simpa only [projectRecord, afterRecordSeal] using
      (Cache.restrict_current key _ raw.2 newer)
  have frame := record_seal_state_frame setup.source.crypto key (.known material) context plaintext
    before ctx.cache domain present markers raw supported
  have afterCache : (Known.afterSeal ctx next (materialSealInput (.known material) context plaintext) raw.1 raw.2).cache = raw.2 := rfl
  simpa only [replaceSourceRecord, newCache, afterCache] using congrArg
    (fun state => (pure ((some raw.1, state), (next + 1, Known.afterSeal ctx next
      (materialSealInput (.known material) context plaintext) raw.1 raw.2)) :
        ProbComp ((Option CtxRomRecord × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))) frame

/-- An unchecked selected seal restores the same admitted native core and complete current/past Word and CTX state. -/
theorem record_seal_word_hidden_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK Reader Response : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.cache)
    (present : StateCaches key ctx.cache before)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((recordSealWord decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
    (fun result => ((some result.1, result.2), (next,
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
        ⟨nonce, context, plaintext⟩ result.1 result.2.1.1.server.world.world.primitive.2))) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (sourceSealCore setup codec (materialKey (.hidden nonce) key)
            (materialSealInput (.hidden nonce) context plaintext))).run (projectState key ctx.cache before)) := by
  rw [record_seal_word_hidden_run decode setup.source.crypto key setup.source world stop direction ordinal
    nonce context plaintext before next ctx, source_world_work_run]
  simp only [simulateQ_map]
  have worldBefore : (projectState key ctx.cache before).1.1.server.world.world =
      projectRecord key ctx.cache before.1.1.server.world.world := rfl
  rw [worldBefore, ← record_material_core_source setup codec world stop key (.hidden nonce) context plaintext
    before.1.1.server.world.world ctx.cache domain]
  simp only [bind_pure_comp, Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  have newer := record_seal_domain setup.source.crypto key (.hidden nonce) context plaintext
    before.1.1.server.world.world.primitive.2 ctx.cache domain raw supported
  have newCache : (projectRecord key raw.2
      (afterRecordSeal (.hidden nonce) context raw.1 before.1.1.server.world.world)).primitive.2 = raw.2 := by
    simpa only [projectRecord, afterRecordSeal] using
      (Cache.restrict_current key _ raw.2 newer)
  have frame := record_seal_state_frame setup.source.crypto key (.hidden nonce) context plaintext
    before ctx.cache domain present markers raw supported
  have afterCache : (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
      ⟨nonce, context, plaintext⟩ raw.1 raw.2).cache = raw.2 := rfl
  simpa only [replaceSourceRecord, newCache, afterCache] using congrArg
    (fun state => (pure ((some raw.1, state), (next,
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
        ⟨nonce, context, plaintext⟩ raw.1 raw.2)) :
        ProbComp ((Option CtxRomRecord × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))) frame

private theorem record_call_untouched (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {A : Type} (work : OracleComp Known.Spec A) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : Known.Untouched before)
    (result : A × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key) work).run before)) :
    Known.Untouched result.2 :=
  simulateQ_run_preserves_inv_of_query (Component.source decode crypto key) Known.Untouched
    (source_preserves decode crypto key) work before held result supported

private theorem record_prefix_finish {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : Pqxdh.Crypto) (key : CtxKey) (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (ctx after : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) (raw : CtxRomRecord × CtxRO.QueryCache)
    (supported : raw ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext))).run ctx.2.cache))
    (cache : after.2.cache = raw.2) (untouched : Known.Untouched after) :
    PrefixInv key after (replaceRecord
      (afterRecordSeal material context raw.1 before.1.1.server.world.world) before) := by
  have newer := record_seal_domain crypto key material context plaintext
    before.1.1.server.world.world.primitive.2 ctx.2.cache held.1 raw supported
  have extension := MldsaSharedAuthentication.run_cache_persists
    (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext)) ctx.2.cache raw supported
  rw [PrefixInv, cache]
  refine ⟨newer, ⟨Cache.domain_present key _ _ newer, ?_⟩,
    replace_record_seal_native_local key material context raw.1 before held.2.2.1, untouched⟩
  intro entry member
  exact Cache.present_mono key _ ctx.2.cache raw.2 (held.2.1.2 entry member) extension

/-- Every supported component seal derives its complete post-prefix from the same actual query, with no nonce-admission or postcondition premise. -/
theorem record_seal_word_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : (Option CtxRomRecord × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWord decode material context plaintext).run before))).run (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  have untouched := record_call_untouched decode crypto key
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((recordSealWord decode material context plaintext).run before)) (next, ctx) held.2.2.2 result supported
  cases material with
  | known value =>
      rw [record_seal_word_known_run decode crypto key decode kdf world stop direction ordinal value context plaintext
        before next ctx held.2.2.2] at supported
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact record_prefix_finish crypto key (.known value) context plaintext before (next, ctx) _ held raw reached rfl untouched
  | hidden nonce =>
      rw [record_seal_word_hidden_run decode crypto key kdf world stop direction ordinal nonce context plaintext
        before next ctx] at supported
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact record_prefix_finish crypto key (.hidden nonce) context plaintext before (next, ctx) _ held raw reached rfl untouched

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_known_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_known_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hidden_seal_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_state_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_material_core_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.known_seal_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_state_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_preserves,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_domain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_hidden_fresh_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat]

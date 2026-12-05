-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealWorldSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotWorldFrame

/-! A typed material seal retains the whole current Word and every old native/provider/root receipt. New cache-domain and extension facts come from the actual reached seal query; the old cache cuts and passive marker locality are incoming initialized-prefix facts. The component nonce-refusal branch remains separate from the unstopped native source. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Actual typed material sealing commits only the complete reached current World. -/
noncomputable def sealWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : Pqxdh.Crypto) (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) : ServiceM n source P KemSK (Option CtxRomRecord) :=
  worldWork (sealWorld crypto decode material context plaintext)

/-- Actual seal support derives the new-domain/extension frame internally and retains every complete old receipt and provider. -/
theorem material_seal_state_frame {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : Pqxdh.Crypto) (key : CtxKey) (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (cache : CtxRO.QueryCache)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 cache)
    (present : StateCaches key cache before)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests)
    (result : CtxRomRecord × CtxRO.QueryCache)
    (supported : result ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext))).run cache)) :
    projectState key result.2 (replaceRecord
      (afterMaterialSeal crypto material context plaintext before.1.1.server.world.world) before) =
      replaceSourceRecord
        (projectRecord key result.2 (afterMaterialSeal crypto material context plaintext before.1.1.server.world.world))
        (projectState key cache before) := by
  have newer := material_seal_domain crypto key material context plaintext
    before.1.1.server.world.world.primitive.2 cache domain result supported
  have extension := MldsaSharedAuthentication.run_cache_persists
    (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext)) cache result supported
  exact replace_record_source key cache result.2
    (afterMaterialSeal crypto material context plaintext before.1.1.server.world.world) before
    domain newer present extension markers

/-- The actual known-call program retains full Word and CTX histories, including equal-byte aliases in either mode. -/
theorem seal_word_known_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Known.Untouched (next, ctx)) :
    (simulateQ (Known.source real targetDecode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((sealWord crypto decode (.known material) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto (materialKey (.known material) key)
          (materialSealInput (.known material) context plaintext))).run ctx.cache
        pure ((some result.1, replaceRecord
          (afterMaterialSeal crypto (.known material) context plaintext before.1.1.server.world.world) before),
          (next + 1, Known.afterSeal ctx next (materialSealInput (.known material) context plaintext) result.1 result.2))) := by
  rw [sealWord, world_work_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [seal_world_known real targetDecode crypto key decode kdf world stop direction ordinal material context plaintext
    before.1.1.server.world.world next ctx untouched]
  simp only [map_bind, map_pure]

/-- The actual fresh selected call keeps complete current/past native state together with its exact reached CTX history. -/
theorem seal_word_hidden_fresh_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (fresh : nonce ∉ ctx.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((sealWord crypto decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key ⟨nonce, context, plaintext⟩)).run ctx.cache
        pure ((some result.1, replaceRecord
          (afterMaterialSeal crypto (.hidden nonce) context plaintext before.1.1.server.world.world) before),
          (next, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
            ⟨nonce, context, plaintext⟩ result.1 result.2))) := by
  rw [sealWord, world_work_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [seal_world_hidden_fresh decode crypto key kdf world stop direction ordinal nonce context plaintext
    before.1.1.server.world.world next ctx fresh]
  simp only [map_bind, map_pure]

/-- Repeated selected component nonces retain the complete unchanged Word and CTX state, without an unstopped-source equality. -/
theorem seal_word_hidden_repeat_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (used : nonce ∈ ctx.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((sealWord crypto decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      pure ((none, before), (next, ctx)) := by
  rw [sealWord, world_work_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [seal_world_hidden_repeat decode crypto key kdf world stop direction ordinal nonce context plaintext
    before.1.1.server.world.world next ctx used]
  simp only [map_pure]
  rfl

/-- Known material restores the literal admitted native seal/hash core with the entire original Word and every CTX history. -/
theorem seal_word_known_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK Reader Response : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (real : Bool) (targetDecode : RawDecoder) (key : CtxKey) (decode : RawDecoder)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.cache)
    (present : StateCaches key ctx.cache before)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests)
    (untouched : Known.Untouched (next, ctx)) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real targetDecode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((sealWord setup.source.crypto decode (.known material) context plaintext).run before))).run (next, ctx) =
    (fun result => ((some result.1, result.2), (next + 1, Known.afterSeal ctx next
      (materialSealInput (.known material) context plaintext) result.1 result.2.1.1.server.world.world.primitive.2))) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (sourceSealCore setup codec (materialKey (.known material) key)
            (materialSealInput (.known material) context plaintext))).run (projectState key ctx.cache before)) := by
  rw [seal_word_known_run real targetDecode setup.source.crypto key decode setup.source world stop direction ordinal
    material context plaintext before next ctx untouched, source_world_work_run]
  simp only [simulateQ_map]
  have worldBefore : (projectState key ctx.cache before).1.1.server.world.world =
      projectRecord key ctx.cache before.1.1.server.world.world := rfl
  rw [worldBefore, ← material_core_source setup codec world stop key (.known material) context plaintext
    before.1.1.server.world.world ctx.cache domain]
  simp only [bind_pure_comp, Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  have newer := material_seal_domain setup.source.crypto key (.known material) context plaintext
    before.1.1.server.world.world.primitive.2 ctx.cache domain raw supported
  have newCache : (projectRecord key raw.2
      (afterMaterialSeal setup.source.crypto (.known material) context plaintext before.1.1.server.world.world)).primitive.2 = raw.2 := by
    simpa only [projectRecord, afterMaterialSeal] using
      (Cache.restrict_current key _ raw.2 newer)
  have frame := material_seal_state_frame setup.source.crypto key (.known material) context plaintext
    before ctx.cache domain present markers raw supported
  have afterCache : (Known.afterSeal ctx next (materialSealInput (.known material) context plaintext) raw.1 raw.2).cache = raw.2 := rfl
  simpa only [replaceSourceRecord, newCache, afterCache] using congrArg
    (fun state => (pure ((some raw.1, state), (next + 1, Known.afterSeal ctx next
      (materialSealInput (.known material) context plaintext) raw.1 raw.2)) :
        ProbComp ((Option CtxRomRecord × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))) frame

/-- A locally fresh selected seal restores the same admitted native core and complete current/past Word and CTX state. -/
theorem seal_word_hidden_fresh_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK Reader Response : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.cache)
    (present : StateCaches key ctx.cache before)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests)
    (fresh : nonce ∉ ctx.selected.1.usedNonces) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source true decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((sealWord setup.source.crypto decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
    (fun result => ((some result.1, result.2), (next,
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
        ⟨nonce, context, plaintext⟩ result.1 result.2.1.1.server.world.world.primitive.2))) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (sourceSealCore setup codec (materialKey (.hidden nonce) key)
            (materialSealInput (.hidden nonce) context plaintext))).run (projectState key ctx.cache before)) := by
  rw [seal_word_hidden_fresh_run decode setup.source.crypto key setup.source world stop direction ordinal
    nonce context plaintext before next ctx fresh, source_world_work_run]
  simp only [simulateQ_map]
  have worldBefore : (projectState key ctx.cache before).1.1.server.world.world =
      projectRecord key ctx.cache before.1.1.server.world.world := rfl
  rw [worldBefore, ← material_core_source setup codec world stop key (.hidden nonce) context plaintext
    before.1.1.server.world.world ctx.cache domain]
  simp only [bind_pure_comp, Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  have newer := material_seal_domain setup.source.crypto key (.hidden nonce) context plaintext
    before.1.1.server.world.world.primitive.2 ctx.cache domain raw supported
  have newCache : (projectRecord key raw.2
      (afterMaterialSeal setup.source.crypto (.hidden nonce) context plaintext before.1.1.server.world.world)).primitive.2 = raw.2 := by
    simpa only [projectRecord, afterMaterialSeal] using
      (Cache.restrict_current key _ raw.2 newer)
  have frame := material_seal_state_frame setup.source.crypto key (.hidden nonce) context plaintext
    before ctx.cache domain present markers raw supported
  have afterCache : (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
      ⟨nonce, context, plaintext⟩ raw.1 raw.2).cache = raw.2 := rfl
  simpa only [replaceSourceRecord, newCache, afterCache] using congrArg
    (fun state => (pure ((some raw.1, state), (next,
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
        ⟨nonce, context, plaintext⟩ raw.1 raw.2)) :
        ProbComp ((Option CtxRomRecord × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))) frame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sealWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sealWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_state_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_state_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_known_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_known_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_fresh_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_fresh_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_repeat_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_repeat_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_fresh_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_fresh_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sealWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sealWorld,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_core_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_state_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_known_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_fresh_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_core_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_state_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_word_hidden_fresh_run]

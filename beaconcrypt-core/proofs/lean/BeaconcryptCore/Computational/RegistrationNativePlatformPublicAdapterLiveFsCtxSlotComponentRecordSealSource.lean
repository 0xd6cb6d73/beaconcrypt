-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordSealNative

/-! The unfiltered typed seal and its original counted source companion share the SAME actual ROM reply/cache. Full native Word and exact CTX histories are restored jointly at the actual source key. This normal form is source-only; the later raw AD/writer wrapper must supply its actual branches internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

private def convertedCounts (before : PqxdhRecordLiftWorld.Counts) : PqxdhRecordLiftWorld.Counts :=
  {before with
    native := Function.update before.native RawCtxMixedOwner.CallKind.hash (before.native .hash + 1)
    effects := Function.update before.effects PqxdhRecordLiftInterface.EffectKind.hash (before.effects .hash - 1)}

private def convertedSource
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive := (convertedCounts record.primitive.1, record.primitive.2)} before

private def sealedSource (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with
      uniform := record.primitive.1.uniform + Known.hashBill bytes record.primitive.2
      native := (Function.update
        (Function.update record.primitive.1.native RawCtxMixedOwner.CallKind.sealing
          (record.primitive.1.native .sealing + 1))
        RawCtxMixedOwner.CallKind.hash (record.primitive.1.native .hash + 1))}, cache)} before

private theorem typed_core_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : Direction → Nat) (key : CtxKey) (input : CtxSealInput)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((sourceSealCore setup codec key input).run before) =
      (fun raw => (⟨(setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).1,
        (setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2,
        setup.source.crypto.aeadSeal_tag_length _ _ _ _, raw.1⟩,
        {before with primitive :=
          ({ before.primitive.1 with
            uniform := before.primitive.1.uniform + Known.hashBill
              (outerInput key input.nonce input.context
                (setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2) before.primitive.2
            native := Function.update before.primitive.1.native RawCtxMixedOwner.CallKind.sealing (before.primitive.1.native .sealing + 1)
            effects := Function.update before.primitive.1.effects PqxdhRecordLiftInterface.EffectKind.hash (before.primitive.1.effects .hash + 1) }, raw.2) })) <$>
      (ctxRandomOracle ((), outerInput key input.nonce input.context
        (setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2)).run before.primitive.2 := by
  have native := native_sealing_run setup codec
    ⟨key.toList, input.nonce.toList, input.context.ad.bytes, input.plaintext⟩ before.primitive
  dsimp only [StateT.run] at native
  simp only [sourceSealCore, StateT.run, simulateQ_bind, simulateQ_pure]
  rw [native]
  simp only [simulateQ_pure, pure_bind]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    PqxdhRecordLiftInterface.effectKind, StateT.run, simulateQ_bind, simulateQ_pure,
    original_coins_source]
  have counted := Known.counted_hash_source
    (outerInput key input.nonce input.context
      (setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2)
    before.primitive.2 before.primitive.1.uniform
  dsimp only [StateT.run] at counted
  rw [counted]
  simp only [bind_pure_comp, Functor.map_map]

private theorem converted_source_cache
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (convertedSource before).1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := rfl

private theorem sealed_source_cache (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (sealedSource bytes cache before).1.1.server.world.world.primitive.2 = cache := rfl

/-- The counter-converted typed source companion is exactly one actual ROM result with the ordinary seal/hash counters and the complete reached native Word, without any source-state condition. -/
theorem ordinary_source_seal_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (key : CtxKey) (input : CtxSealInput) (world : CellService.World) (stop : Direction → Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    let sealed := setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext
    let bytes := outerInput key input.nonce input.context sealed.2
    (fun result => (result.1, convertedSource result.2)) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (sourceSealCore setup codec key input)).run before) =
      (fun raw => (⟨sealed.1, sealed.2, setup.source.crypto.aeadSeal_tag_length _ _ _ _, raw.1⟩,
        sealedSource bytes raw.2 before)) <$>
          (ctxRandomOracle ((), bytes)).run before.1.1.server.world.world.primitive.2 := by
  dsimp only
  rw [source_world_work_run, simulateQ_map, typed_core_run]
  simp only [Functor.map_map]
  congr 1
  funext raw
  simp [convertedSource, convertedCounts, sealedSource, replaceSourceRecord]

private def sealContextAfter (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (record : CtxRomRecord) (cache : CtxRO.QueryCache) :
    Nat × AdaptiveCtxDynamicKnownKeys.SourceState :=
  match material with
  | .known value => (before.1 + 1, Known.afterSeal before.2 before.1
      (materialSealInput (.known value) context plaintext) record cache)
  | .hidden nonce => (before.1, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before.2
      ⟨nonce, context, plaintext⟩ record cache)

/-- At the SAME actual selected source key, one literal unfiltered typed component restores the complete native Word JOINTLY with exact known/selected histories and the SAME raw ROM cache; only incoming local Prefix is required. -/
theorem raw_seal_word_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    let actualKey := materialKey material key
    let input := materialSealInput material context plaintext
    let sealed := setup.source.crypto.aeadSeal actualKey.toList input.nonce.toList context.ad.bytes plaintext
    let bytes := outerInput actualKey input.nonce context sealed.2
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((rawSealWord decode material context plaintext).run before))).run ctx =
      (fun raw =>
        let record : CtxRomRecord := ⟨sealed.1, sealed.2, setup.source.crypto.aeadSeal_tag_length _ _ _ _, raw.1⟩
        ((some record, sealedSource bytes raw.2 (projectState key ctx.2.cache before)),
          sealContextAfter material context plaintext ctx record raw.2)) <$>
            (ctxRandomOracle ((), bytes)).run ctx.2.cache := by
  dsimp only
  rw [raw_seal_word_counted_source setup codec decode key world stop direction ordinal
    material context plaintext before ctx held]
  change (fun result => ((some result.1, convertedSource result.2),
    sealContextAfter material context plaintext ctx result.1 result.2.1.1.server.world.world.primitive.2)) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (sourceSealCore setup codec (materialKey material key) (materialSealInput material context plaintext))).run
            (projectState key ctx.2.cache before)) = _
  have current : (projectState key ctx.2.cache before).1.1.server.world.world.primitive.2 = ctx.2.cache := by
    change Cache.restrict key before.1.1.server.world.world.primitive.2 ctx.2.cache = ctx.2.cache
    exact Cache.restrict_current key _ _ held.1
  have normalized := ordinary_source_seal_run setup codec (materialKey material key)
    (materialSealInput material context plaintext) world stop (projectState key ctx.2.cache before)
  have wrapped := congrArg (fun work => (fun result =>
    ((some result.1, result.2), sealContextAfter material context plaintext ctx result.1
      result.2.1.1.server.world.world.primitive.2)) <$> work) normalized
  cases material <;> simpa only [Functor.map_map, current, materialSealInput,
    converted_source_cache, sealed_source_cache] using wrapped

/-- Actual supported unfiltered component sealing returns a record for either Slot constructor. The proof derives this from the SAME joint source run and internal future-known invariant, with no nonce/reply/source premise. -/
theorem raw_seal_word_present
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option CtxRomRecord × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode setup.source.crypto key)
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((rawSealWord decode material context plaintext).run before))).run ctx)) :
    ∃ record, result.1.1 = some record := by
  have mapped : ((result.1.1, projectState key result.2.2.cache result.1.2), result.2) ∈ support
      ((fun actual => ((actual.1.1, projectState key actual.2.2.cache actual.1.2), actual.2)) <$>
        (simulateQ (Component.source decode setup.source.crypto key)
          (simulateQ (evaluateCells setup.source world stop direction ordinal)
            ((rawSealWord decode material context plaintext).run before))).run ctx) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [raw_seal_word_source setup codec decode key world stop direction ordinal
    material context plaintext before ctx held, support_map] at mapped
  obtain ⟨raw, _, same⟩ := mapped
  exact ⟨_, (congrArg (fun actual => actual.1.1) same).symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_source_seal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_source_seal_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_present
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_source_seal_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_counted_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_source_seal_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_current]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_present includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_source]

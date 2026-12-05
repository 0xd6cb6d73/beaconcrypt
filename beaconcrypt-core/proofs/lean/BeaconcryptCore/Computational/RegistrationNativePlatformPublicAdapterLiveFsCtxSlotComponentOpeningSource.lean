-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningWord

/-! The proof-side native compound core performs the original charged World hash once and only then the ordinary conditional base opening. It is a comparison computation over already native material, not an executable selected-key capability in the slot handler. Exact interpretation retains the same sampler, complete World and reached cache on every optional reply. Beacon pre-call marker and full controller wiring remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem source_state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (change : A → B) (work : StateT S m A) (before : S) :
    (change <$> work) before = (fun result => (change result.1, result.2)) <$> work before := by
  change (change <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Proof-side native comparison retains the actual one charged hash before its source digest gate and ordinary base opening. -/
noncomputable def nativePayloadCore {n : Nat} (crypto : Pqxdh.Crypto)
    (input : RawCtxWholeOwner.OpenInput) (slices : RawCtxFrameDecoding.Slices) :
    StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n)
      (OracleComp (CellService.Spec + unifSpec)) (Option Pqxdh.Bytes) := do
  let digest ← RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH
    (.inr (.hash (RawCtxSourceOpen.hashInput input slices)))
  pure (if digest.toList = slices.commitment then
    RawCtxSourceOpen.baseOpen crypto (RawCtxSourceOpen.baseInput input slices) else none)

/-- The literal native World hash retains its original offset, one effect charge, same cache and exact conditional reply. -/
theorem native_payload_core_run {n : Nat} (crypto : Pqxdh.Crypto)
    (input : RawCtxWholeOwner.OpenInput) (slices : RawCtxFrameDecoding.Slices)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    simulateQ (CellService.impl kdf world stop + CellService.coins)
      ((nativePayloadCore crypto input slices).run before) =
      (fun result => (if result.1.toList = slices.commitment then
          RawCtxSourceOpen.baseOpen crypto (RawCtxSourceOpen.baseInput input slices) else none,
        { before with primitive :=
          ({ before.primitive.1 with
            uniform := before.primitive.1.uniform + Known.hashBill (RawCtxSourceOpen.hashInput input slices) before.primitive.2
            effects := Function.update before.primitive.1.effects PqxdhRecordLiftInterface.EffectKind.hash
              (before.primitive.1.effects .hash + 1) }, result.2) })) <$>
        (ctxRandomOracle ((), RawCtxSourceOpen.hashInput input slices)).run before.primitive.2 := by
  have counted := Known.counted_hash_source (RawCtxSourceOpen.hashInput input slices) before.primitive.2 before.primitive.1.uniform
  dsimp only [StateT.run] at counted
  simp only [nativePayloadCore, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH, StateT.run, source_state_map_apply,
    simulateQ_map, original_coins_source, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH,
    PqxdhRecordLiftInterface.effectKind, bind_pure_comp, Functor.map_map]
  rw [counted]
  simp only [Functor.map_map]

/-- Actual component interpretation restores the complete original charged native World core and every CTX history at the same single hash. -/
theorem payload_world_source {n : Nat} (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : Cache.Domain key before.primitive.2 ctx.cache) :
    let input := payloadInput material prepared payload context
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)
    let canonical := AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next material ctx)
    let target := RawCtxCanonicalOpening.selectedTarget native (RawCtxNativeFramePrelude.contextSlices context)
      (payload_parsed payload ad sender context admitted) (payload_width material prepared payload context)
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((payloadWorld material prepared payload context).run before))).run (next, ctx) =
      (fun result => ((result.1, result.2), (Material.nextAfterOpening next input,
        RawCtxSelectedMessageOpening.retain next material ctx
          (RawCtxCanonicalOpening.afterOpening canonical target result.2.primitive.2)))) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((nativePayloadCore crypto native (RawCtxNativeFramePrelude.contextSlices context)).run
            (projectRecord key ctx.cache before)) := by
  have current := Cache.restrict_current key before.primitive.2 ctx.cache held
  have originalCache : (projectRecord key ctx.cache before).primitive.2 = ctx.cache := by
    simp only [projectRecord, current]
  have retainedCache (canonical : AdaptiveCtxCanonical.CanonicalState)
      (target : CtxUnclaimedAcceptance.Target) (cache : CtxRO.QueryCache) :
      (RawCtxSelectedMessageOpening.retain next material ctx
        (RawCtxCanonicalOpening.afterOpening canonical target cache)).cache = cache := by
    cases material <;> rfl
  have address := payload_address_source key material prepared payload context
  dsimp only [payloadInput, payloadContext, RawCtxInterpretedArguments.mapInput,
    RawCtxInterpretedArguments.toOpenInput] at address
  rw [payload_world_run key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal]
  dsimp only [payloadInput, payloadContext, RawCtxInterpretedArguments.mapInput,
    RawCtxInterpretedArguments.toOpenInput]
  rw [native_payload_core_run, address]
  simp only [originalCache, retainedCache, Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  have restored := after_payload_hash_source key ctx.cache material prepared context before held raw supported
  simp only [restored, RawCtxNativeFramePrelude.contextSlices]
  rfl

/-- Proof-side native full-Word comparison changes only the actual reached current World. -/
noncomputable def nativePayloadWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : Pqxdh.Crypto) (input : RawCtxWholeOwner.OpenInput) (slices : RawCtxFrameDecoding.Slices) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Option Pqxdh.Bytes) :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH (nativePayloadCore crypto input slices)

/-- Same-query component interpretation restores the complete original Word and all CTX histories, deriving every historical cache/marker frame internally. -/
theorem payload_word_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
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
          ((payloadWord material prepared payload context).run before))).run (next, ctx) =
      (fun result => ((result.1, result.2), (Material.nextAfterOpening next input,
        RawCtxSelectedMessageOpening.retain next material ctx
          (RawCtxCanonicalOpening.afterOpening canonical target result.2.1.1.server.world.world.primitive.2)))) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((nativePayloadWord crypto native (RawCtxNativeFramePrelude.contextSlices context)).run
            (projectState key ctx.cache before)) := by
  dsimp only
  let extend := fun (work : ProbComp ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))) =>
    (fun result => ((result.1.1, replaceSourceRecord result.1.2 (projectState key ctx.cache before)), result.2)) <$> work
  have core := congrArg extend
    (payload_world_source key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
      before.1.1.server.world.world next ctx held.1)
  calc
    _ = (fun result => ((result.1.1,
        replaceSourceRecord (projectRecord key result.2.2.cache result.1.2) (projectState key ctx.cache before)), result.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((payloadWorld material prepared payload context).run before.1.1.server.world.world))).run (next, ctx) := by
        rw [payload_word_run]
        simp only [Functor.map_map]
        rw [← bind_pure_comp, ← bind_pure_comp]
        apply bind_congr_of_forall_mem_support
        intro raw supported
        have facts := payload_world_cached key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
          before.1.1.server.world.world next ctx held.1 raw supported
        exact congrArg (fun state => (pure ((raw.1.1, state), raw.2) :
          ProbComp ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
            (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))))
          (replace_record_source key ctx.cache raw.2.2.cache raw.1.2 before held.1 facts.2.1 held.2.1 facts.2.2.1 held.2.2.1.2)
    _ = _ := by
        have worldBefore : (projectState key ctx.cache before).1.1.server.world.world =
            projectRecord key ctx.cache before.1.1.server.world.world := rfl
        have wordCache (record : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
            (replaceSourceRecord record (projectState key ctx.cache before)).1.1.server.world.world.primitive.2 =
              record.primitive.2 := rfl
        simpa only [extend, nativePayloadWord, source_world_work_run, simulateQ_map, Functor.map_map,
          worldBefore, wordCache] using core

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.nativePayloadCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.nativePayloadCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.native_payload_core_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.native_payload_core_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.nativePayloadWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.nativePayloadWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.native_payload_core_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.native_payload_core_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_address_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_world_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.nativePayloadCore includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.nativePayloadWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.nativePayloadCore excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordCallbacksH]

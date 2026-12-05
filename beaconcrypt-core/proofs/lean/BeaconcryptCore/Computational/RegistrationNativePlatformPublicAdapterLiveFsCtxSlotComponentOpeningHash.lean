-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningInput

/-! The actual compound initial opening uses one shared hash at the public-ciphertext/formal-key address. Its source-only World metadata retains the exact pre-query hit/miss bill and one original hash-effect charge, with no persistent Beacon AEAD charge. Actual hash support supplies the new cache domain and old-cut reconstruction internally. This leaf does not append the separate conditional Beacon record marker or claim a complete Finish controller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

private theorem opening_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem opening_pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- Original opening hash metadata retains every reached World field and charges the actual old-cache bill and one hash effect. -/
def afterPayloadHash {n : Nat} (material : Slot) (prepared : U64) (context : record.OpenFrameContext)
    (before : RecordState n) : RecordState n :=
  { before with primitive := ((fun key cache =>
      let oldCache := Cache.restrict key before.primitive.2 cache
      let counts := before.primitive.1 key oldCache
      { counts with
        uniform := counts.uniform + Known.hashBill (payloadAddress material prepared context key).2 oldCache
        effects := Function.update counts.effects PqxdhRecordLiftInterface.EffectKind.hash (counts.effects .hash + 1) }),
      Cache.touch before.primitive.2 (payloadAddress material prepared context)) }

/-- Supported actual hash work derives the exact new current domain, including hits and aliases. -/
theorem payload_hash_domain (key : CtxKey) (cut : Cache.Cut) (cache : CtxRO.QueryCache)
    (material : Slot) (prepared : U64) (context : record.OpenFrameContext)
    (held : Cache.Domain key cut cache) (result : CtxDigest × CtxRO.QueryCache)
    (supported : result ∈ support ((ctxRandomOracle (payloadAddress material prepared context key)).run cache)) :
    Cache.Domain key (Cache.touch cut (payloadAddress material prepared context)) result.2 := by
  simpa only [Cache.Domain, Cache.touch] using
    public_hash_domain key cut cache (payloadAddress material prepared context key).2 held result supported

/-- The exact old-cut count reconstruction is local at the actual new cut, with no blanket mask or charge erasure. -/
theorem after_payload_hash_local {n : Nat} (key : CtxKey) (material : Slot)
    (prepared : U64) (context : record.OpenFrameContext) (before : RecordState n) :
    RecordLocal key (afterPayloadHash material prepared context before) :=
  Cache.local_restrict (A := PqxdhRecordLiftWorld.Counts) key before.primitive.2
    (Cache.touch before.primitive.2 (payloadAddress material prepared context))
    (fun key cache => { before.primitive.1 key cache with
      uniform := (before.primitive.1 key cache).uniform + Known.hashBill (payloadAddress material prepared context key).2 cache
      effects := Function.update (before.primitive.1 key cache).effects PqxdhRecordLiftInterface.EffectKind.hash
        ((before.primitive.1 key cache).effects .hash + 1) })
    (Cache.below_touch key before.primitive.2 (payloadAddress material prepared context))

/-- The same supported original hash restores its actual cache, uniform offset and one hash-effect charge while retaining the complete World. -/
theorem after_payload_hash_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (material : Slot) (prepared : U64) (context : record.OpenFrameContext) (before : RecordState n)
    (held : Cache.Domain key before.primitive.2 cache) (result : CtxDigest × CtxRO.QueryCache)
    (supported : result ∈ support ((ctxRandomOracle (payloadAddress material prepared context key)).run cache)) :
    projectRecord key result.2 (afterPayloadHash material prepared context before) =
      { projectRecord key cache before with primitive :=
        ({ (projectRecord key cache before).primitive.1 with
          uniform := (projectRecord key cache before).primitive.1.uniform +
            Known.hashBill (payloadAddress material prepared context key).2 cache
          effects := Function.update (projectRecord key cache before).primitive.1.effects
            PqxdhRecordLiftInterface.EffectKind.hash ((projectRecord key cache before).primitive.1.effects .hash + 1) }, result.2) } := by
  have extension := (MldsaSharedAuthentication.query_cached
    (payloadAddress material prepared context key).2 cache result supported).1
  have old := Cache.restrict_extension key before.primitive.2 cache result.2 held extension
  have current := Cache.restrict_current key before.primitive.2 cache held
  have newer := Cache.restrict_current key (Cache.touch before.primitive.2 (payloadAddress material prepared context)) result.2
    (payload_hash_domain key before.primitive.2 cache material prepared context held result supported)
  simp only [projectRecord, afterPayloadHash, newer, old, current]

/-- The admitted source opening has one actual hash before its conditional base opening, retaining the full reached cache even on rejection. -/
theorem source_opening_hash_run (crypto : Pqxdh.Crypto) (input : RawCtxWholeOwner.OpenInput)
    (target : CtxUnclaimedAcceptance.Target) (before : AdaptiveCtxCanonical.CanonicalState)
    (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices)
    (width : input.context.associatedData.length = 151) :
    RawCtxCanonicalOpening.sourceOpening crypto input target before =
      (fun result => (if result.1.toList = slices.commitment then
          RawCtxSourceOpen.baseOpen crypto (RawCtxSourceOpen.baseInput input slices) else none,
        RawCtxCanonicalOpening.afterOpening before target result.2)) <$>
        (ctxRandomOracle ((), RawCtxSourceOpen.hashInput input slices)).run before.ctx.cache := by
  simp only [RawCtxCanonicalOpening.sourceOpening, RawCtxSourceOpen.openInput, parsed,
    ite_eq_left width, RawCtxSourceOpen.openSlices_rom, simulateQ_map, simulateQ_spec_query,
    StateT.run_map, Functor.map_map, bind_pure_comp]

/-- One literal compound opening updates only its actual hash metadata; malformed payloads retain the old World and make no component query. -/
noncomputable def payloadWorld {n : Nat} (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) :
    StateT (RecordState n) (OracleComp ServiceSpec) (Option Pqxdh.Bytes) := fun before => do
  let reply ← simulateQ ctxQueries (payloadCall material prepared payload context)
  pure (reply, match RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) with
    | none => before
    | some _ => afterPayloadHash material prepared context before)

/-- The actual admitted compound callback retains one hash, its digest-gated reply, complete World and all selected/known histories even on None. -/
theorem payload_world_run {n : Nat} (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) :
    let input := payloadInput material prepared payload context
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)
    let canonical := AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next material ctx)
    let target := RawCtxCanonicalOpening.selectedTarget native (RawCtxNativeFramePrelude.contextSlices context)
      (payload_parsed payload ad sender context admitted) (payload_width material prepared payload context)
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadWorld material prepared payload context).run before))).run (next, ctx) =
      (fun result => ((if result.1.toList = absBytes context.commitment then
          RawCtxSourceOpen.baseOpen crypto (RawCtxSourceOpen.baseInput native (RawCtxNativeFramePrelude.contextSlices context))
          else none, afterPayloadHash material prepared context before),
        (Material.nextAfterOpening next input,
          RawCtxSelectedMessageOpening.retain next material ctx
            (RawCtxCanonicalOpening.afterOpening canonical target result.2)))) <$>
        (ctxRandomOracle (payloadAddress material prepared context key)).run ctx.cache := by
  have parsed := payload_parsed payload ad sender context admitted
  have opened := payload_call_source key material prepared payload ad sender context admitted crypto next ctx
  dsimp only [StateT.run] at opened
  simp only [payloadWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, parsed,
    opening_bind_apply, opening_pure_apply]
  rw [opened]
  simp only [bind_map_left]
  rw [source_opening_hash_run crypto _ _ _ _ parsed (payload_width material prepared payload context)]
  rw [payload_address_source]
  dsimp only [payloadInput, payloadContext, RawCtxInterpretedArguments.mapInput,
    RawCtxInterpretedArguments.toOpenInput]
  simp only [bind_pure_comp, Functor.map_map]
  rfl

/-- Every actual admitted opening retains the exact hash answer/cache frame and full World update even when its optional plaintext is absent. -/
theorem payload_world_cached {n : Nat} (key : CtxKey) (material : Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : Cache.Domain key before.primitive.2 ctx.cache)
    (result : (Option Pqxdh.Bytes × RecordState n) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadWorld material prepared payload context).run before))).run (next, ctx))) :
    result.1.2 = afterPayloadHash material prepared context before ∧
      Cache.Domain key result.1.2.primitive.2 result.2.2.cache ∧
      ctx.cache ≤ result.2.2.cache ∧
      ∃ digest, result.2.2.cache (payloadAddress material prepared context key) = some digest := by
  rw [payload_world_run key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal,
    support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have cached := MldsaSharedAuthentication.query_cached
    (payloadAddress material prepared context key).2 ctx.cache raw reached
  refine ⟨rfl, ?_, ?_, raw.1, ?_⟩
  · cases material <;>
      exact payload_hash_domain key before.primitive.2 ctx.cache _ prepared context held raw reached
  · cases material <;> exact cached.1
  · cases material <;> exact cached.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.afterPayloadHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.afterPayloadHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_hash_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_hash_domain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_hash_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_hash_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.source_opening_hash_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.source_opening_hash_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_cached

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_hash_source includes [
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_hash_domain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_hash_local includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_restrict,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_touch]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_call_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.source_opening_hash_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_address_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_cached includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_run,
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_hash_domain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadWorld excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.hash,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.afterPayloadHash excludes [
  Pqxdh.Crypto.aeadSeal,
  Pqxdh.Crypto.aeadOpen,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

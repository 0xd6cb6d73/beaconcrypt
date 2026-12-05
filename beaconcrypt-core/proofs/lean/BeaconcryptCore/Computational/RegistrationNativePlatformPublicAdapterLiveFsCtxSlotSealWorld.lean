-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotNativeHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealing
import BeaconcryptCore.Computational.PqxdhRecordLiftWorld

/-! The native primitive at an admitted typed-seal boundary has one sealing charge and no hidden extra draw. The combined typed seal retains the actual shared-ROM footprint and reconstructs the original pre-query bill from its old cache cut. Fallible allocation and the chronological Server markers remain in their actual enclosing continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The literal admitted native AEAD leaf retains its exact reply/cache, one sealing charge and no extra draw. -/
theorem native_sealing_run {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceSeal.AeadInput) (before : PqxdhRecordLiftWorld.Primitive) :
    (PqxdhRecordLiftWorld.primitives setup codec (.inr (.inl input))).run before =
      pure (some (setup.source.crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext),
        ({ before.1 with native := Function.update before.1.native RawCtxMixedOwner.CallKind.sealing (before.1.native .sealing + 1) }, before.2)) := by
  have native := RawCtxMixedShared.shared_sealing setup.source.crypto codec.frameWrite
    (RawCtxSourceHkdf.kdfImpl setup.source) input ((), before.2)
  dsimp only [StateT.run] at native
  simp only [StateT.run, PqxdhRecordLiftWorld.primitives, PqxdhDeploymentNative.primitives,
    RawCtxMixedOwner.callKind]
  rw [native]
  simp only [simulateQ_pure]
  rfl

/-- Material interpretation occurs only in the source-side address and counter coordinates. -/
def materialKey : Slot → CtxKey → CtxKey
  | .hidden _ => fun key => key
  | .known value => fun _ => RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey value

/-- Both material constructors retain the exact actual nonce and original public sealing input. -/
def materialSealInput (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) : CtxSealInput :=
  ⟨match material with
    | .hidden nonce => nonce
    | .known value => RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce value,
    context, plaintext⟩

/-- The source footprint is the literal shared-ROM address, including aliased key/tag bytes. -/
def materialSealAddress (crypto : Pqxdh.Crypto) (material : Slot) (context : CtxRecordContext)
    (plaintext : List UInt8) : CtxKey → CtxRO.Domain := fun key =>
  let input := materialSealInput material context plaintext
  let actual := materialKey material key
  let base := crypto.aeadSeal actual.toList input.nonce.toList input.context.ad.bytes input.plaintext
  ((), outerInput actual input.nonce input.context base.2)

/-- The complete World retains every old field, with exactly one native seal and shared hash charge. -/
def afterMaterialSeal {n : Nat} (crypto : Pqxdh.Crypto) (material : Slot) (context : CtxRecordContext)
    (plaintext : List UInt8) (before : RecordState n) : RecordState n :=
  { before with primitive := ((fun key cache =>
      let oldCache := Cache.restrict key before.primitive.2 cache
      let counts := before.primitive.1 key oldCache
      { counts with
        uniform := counts.uniform + Known.hashBill (materialSealAddress crypto material context plaintext key).2 oldCache
        native := Function.update counts.native RawCtxMixedOwner.CallKind.sealing (counts.native .sealing + 1)
        effects := Function.update counts.effects PqxdhRecordLiftInterface.EffectKind.hash (counts.effects .hash + 1) }),
      Cache.touch before.primitive.2 (materialSealAddress crypto material context plaintext)) }

/-- The actual typed seal emits one literal selected or known call, without evaluating any source coordinate. -/
noncomputable def sealWorld {n : Nat} (crypto : Pqxdh.Crypto) (decode : RawDecoder)
    (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) :
    StateT (RecordState n) (OracleComp ServiceSpec) (Option CtxRomRecord) := fun before => do
  let reply ← simulateQ ctxQueries (Material.sealingCall decode material context plaintext)
  pure (reply, match reply with
    | none => before
    | some _ => afterMaterialSeal crypto material context plaintext before)

private theorem seal_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem seal_pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem ctx_seal_run (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput)
    (cache : CtxRO.QueryCache) :
    (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run cache =
      (fun result => (⟨(crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).1,
        (crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2,
        crypto.aeadSeal_tag_length _ _ _ _, result.1⟩, result.2)) <$>
      (ctxRandomOracle ((), outerInput key input.nonce input.context
        (crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2)).run cache := by
  rw [ctxSeal, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp]

private theorem seal_query_domain (key : CtxKey) (cut : Cache.Cut) (cache : CtxRO.QueryCache)
    (address : CtxKey → CtxRO.Domain) (domain : Cache.Domain key cut cache)
    (result : CtxDigest × CtxRO.QueryCache)
    (supported : result ∈ support ((ctxRandomOracle (address key)).run cache)) :
    Cache.Domain key (Cache.touch cut address) result.2 := by
  cases found : cache (address key) with
  | none =>
      rw [ctxRandomOracle, QueryImpl.withCaching_run_none _ found] at supported
      simp only [support_map] at supported
      obtain ⟨digest, _reached, rfl⟩ := supported
      exact Cache.domain_touch key cut cache address digest domain
  | some digest =>
      rw [ctxRandomOracle, QueryImpl.withCaching_run_some _ found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      intro query
      by_cases same : query = address key
      · subst query
        simp only [Cache.touch, decide_true, Bool.true_or, found, Option.isSome_some]
      · simpa only [Cache.touch, same, decide_false, Bool.false_or] using domain query

/-- Actual typed-seal support establishes the exact new shared-cache domain without any address-inequality premise. -/
theorem material_seal_domain (crypto : Pqxdh.Crypto) (key : CtxKey) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) (cut : Cache.Cut) (cache : CtxRO.QueryCache)
    (domain : Cache.Domain key cut cache) (result : CtxRomRecord × CtxRO.QueryCache)
    (supported : result ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext))).run cache)) :
    Cache.Domain key (Cache.touch cut (materialSealAddress crypto material context plaintext)) result.2 := by
  rw [ctx_seal_run] at supported
  simp only [support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact seal_query_domain key cut cache (materialSealAddress crypto material context plaintext) domain raw reached

/-- Actual typed-seal support restores every World field and the exact original pre-hash bill and native/effect charges. -/
theorem after_material_seal_source {n : Nat} (crypto : Pqxdh.Crypto) (key : CtxKey) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) (before : RecordState n) (cache : CtxRO.QueryCache)
    (domain : Cache.Domain key before.primitive.2 cache) (result : CtxRomRecord × CtxRO.QueryCache)
    (supported : result ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext))).run cache)) :
    projectRecord key result.2 (afterMaterialSeal crypto material context plaintext before) =
      { projectRecord key cache before with primitive :=
        ({ (projectRecord key cache before).primitive.1 with
          uniform := (projectRecord key cache before).primitive.1.uniform +
            Known.hashBill (materialSealAddress crypto material context plaintext key).2 cache
          native := Function.update (projectRecord key cache before).primitive.1.native RawCtxMixedOwner.CallKind.sealing ((projectRecord key cache before).primitive.1.native .sealing + 1)
          effects := Function.update (projectRecord key cache before).primitive.1.effects PqxdhRecordLiftInterface.EffectKind.hash ((projectRecord key cache before).primitive.1.effects .hash + 1) }, result.2) } := by
  have extension := MldsaSharedAuthentication.run_cache_persists
    (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext)) cache result supported
  have old := Cache.restrict_extension key before.primitive.2 cache result.2 domain extension
  have current := Cache.restrict_current key before.primitive.2 cache domain
  have newer := Cache.restrict_current key
    (Cache.touch before.primitive.2 (materialSealAddress crypto material context plaintext)) result.2
    (material_seal_domain crypto key material context plaintext before.primitive.2 cache domain result supported)
  simp only [projectRecord, afterMaterialSeal, newer, old, current]

/-- A known seal keeps its actual shared query, full World charge and allocated history, including key-byte aliases in either mode. -/
theorem seal_world_known {n : Nat} (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (decode : RawDecoder) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World)
    (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Known.Untouched (next, ctx)) :
    (simulateQ (Known.source real targetDecode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((sealWorld crypto decode (.known material) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto (materialKey (.known material) key)
          (materialSealInput (.known material) context plaintext))).run ctx.cache
        pure ((some result.1, afterMaterialSeal crypto (.known material) context plaintext before),
          (next + 1, Known.afterSeal ctx next (materialSealInput (.known material) context plaintext) result.1 result.2))) := by
  have sealed := Material.known_source real targetDecode crypto key decode material context plaintext next ctx untouched
  dsimp only [StateT.run] at sealed
  simp only [sealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, seal_bind_apply, seal_pure_apply]
  rw [sealed]
  simp only [bind_assoc, pure_bind]
  rfl

/-- A locally fresh selected nonce retains the actual seal, original full World charge and complete selected history. -/
theorem seal_world_hidden_fresh {n : Nat} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (fresh : nonce ∉ ctx.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((sealWorld crypto decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key ⟨nonce, context, plaintext⟩)).run ctx.cache
        pure ((some result.1, afterMaterialSeal crypto (.hidden nonce) context plaintext before),
          (next, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
            ⟨nonce, context, plaintext⟩ result.1 result.2))) := by
  have sealed := Material.hidden_fresh decode crypto key nonce context plaintext next ctx fresh
  dsimp only [StateT.run] at sealed
  simp only [sealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, seal_bind_apply, seal_pure_apply]
  rw [sealed]
  simp only [bind_assoc, pure_bind]

/-- The original selected component nonce refusal does not invent a native charge, hash, draw or source poststate. -/
theorem seal_world_hidden_repeat {n : Nat} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (used : nonce ∈ ctx.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((sealWorld crypto decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      pure ((none, before), (next, ctx)) := by
  have sealed := Material.hidden_repeat decode crypto key nonce context plaintext next ctx used
  dsimp only [StateT.run] at sealed
  simp only [sealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, seal_bind_apply, seal_pure_apply]
  rw [sealed]
  simp only [pure_bind]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialSealInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialSealInput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialSealAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialSealAddress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterMaterialSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterMaterialSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sealWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sealWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_domain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_material_seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_material_seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_world_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_world_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_world_hidden_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_world_hidden_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_world_hidden_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.seal_world_hidden_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sealWorld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.sealingCall,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterMaterialSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run includes [
  BeaconcryptCore.Computational.RawCtxMixedShared.shared_sealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_material_seal_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_domain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension,
  BeaconcryptCore.Computational.MldsaSharedAuthentication.run_cache_persists]

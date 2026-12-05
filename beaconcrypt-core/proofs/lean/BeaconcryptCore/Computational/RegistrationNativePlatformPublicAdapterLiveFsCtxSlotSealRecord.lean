-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealWorldSource

/-! Actual returned CTX tags determine the symbolic source footprint and original bill. The runtime metadata performs no plaintext-dependent AEAD recomputation. Real support derives the same realized address at its actual key internally; no equality at other formal keys or random-replay AEAD tags is asserted. -/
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

/-- Executable record metadata retains the actual nonce of either material constructor. -/
def materialNonce : Slot → CtxNonce
  | .hidden nonce => nonce
  | .known value => RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce value

/-- The formal-key address uses the actual returned public tag and no plaintext or AEAD evaluator. -/
def recordSealAddress (material : Slot) (context : CtxRecordContext) (tag : Pqxdh.Bytes) : CtxKey → CtxRO.Domain :=
  fun key => ((), outerInput (materialKey material key) (materialNonce material) context tag)

/-- Full original World fields survive, with exactly one seal/hash charge at the actual returned-tag address. -/
def afterRecordSeal {n : Nat} (material : Slot) (context : CtxRecordContext) (record : CtxRomRecord)
    (before : RecordState n) : RecordState n :=
  { before with primitive := ((fun key cache =>
      let oldCache := Cache.restrict key before.primitive.2 cache
      let counts := before.primitive.1 key oldCache
      { counts with
        uniform := counts.uniform + Known.hashBill (recordSealAddress material context record.tag key).2 oldCache
        native := Function.update counts.native RawCtxMixedOwner.CallKind.sealing (counts.native .sealing + 1)
        effects := Function.update counts.effects PqxdhRecordLiftInterface.EffectKind.hash (counts.effects .hash + 1) }),
      Cache.touch before.primitive.2 (recordSealAddress material context record.tag)) }

/-- One literal component call retains the complete actual returned record and its tag-based metadata. -/
noncomputable def recordSealWorld {n : Nat} (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) :
    StateT (RecordState n) (OracleComp ServiceSpec) (Option CtxRomRecord) := fun before => do
  let reply ← simulateQ ctxQueries (Material.sealingCall decode material context plaintext)
  pure (reply, match reply with | none => before | some record => afterRecordSeal material context record before)

private theorem record_ctx_seal_run (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput)
    (cache : CtxRO.QueryCache) :
    (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run cache =
      (fun result => (⟨(crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).1,
        (crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2,
        crypto.aeadSeal_tag_length _ _ _ _, result.1⟩, result.2)) <$>
      (ctxRandomOracle ((), outerInput key input.nonce input.context
        (crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2)).run cache := by
  rw [ctxSeal, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp]

private theorem material_nonce_source (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) :
    (materialSealInput material context plaintext).nonce = materialNonce material := by
  cases material <;> rfl

/-- Actual real seal support identifies the returned-tag address at the same source key, without a supplied tag/body law. -/
theorem record_seal_address_source (crypto : Pqxdh.Crypto) (key : CtxKey) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) (cache : CtxRO.QueryCache)
    (result : CtxRomRecord × CtxRO.QueryCache)
    (supported : result ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext))).run cache)) :
    recordSealAddress material context result.1.tag key = materialSealAddress crypto material context plaintext key := by
  rw [record_ctx_seal_run] at supported
  simp only [support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  simp only [recordSealAddress, materialSealAddress, material_nonce_source]
  rfl

/-- The complete real source World is restored pointwise at the actual key using the actual returned tag. -/
theorem after_record_seal_source {n : Nat} (crypto : Pqxdh.Crypto) (key : CtxKey) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) (before : RecordState n) (cache : CtxRO.QueryCache)
    (result : CtxRomRecord × CtxRO.QueryCache)
    (supported : result ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext))).run cache)) :
    projectRecord key result.2 (afterRecordSeal material context result.1 before) =
      projectRecord key result.2 (afterMaterialSeal crypto material context plaintext before) := by
  have address := record_seal_address_source crypto key material context plaintext cache result supported
  have restricted : Cache.restrict key (Cache.touch before.primitive.2 (recordSealAddress material context result.1.tag)) result.2 =
      Cache.restrict key (Cache.touch before.primitive.2 (materialSealAddress crypto material context plaintext)) result.2 := by
    apply QueryCache.ext
    intro query
    simp only [Cache.restrict, QueryCache.ofFn, Cache.touch, address]
  simp only [projectRecord, afterRecordSeal, afterMaterialSeal, restricted, address]

/-- The returned-record coordinates preserve the literal admitted native AEAD and one charged shared hash with the same full World and sampler. -/
theorem record_material_core_source {n : Nat} {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : Direction → Nat) (key : CtxKey)
    (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (cache : CtxRO.QueryCache) (domain : Cache.Domain key before.primitive.2 cache) :
    (fun result => (result.1, projectRecord key result.2 (afterRecordSeal material context result.1 before))) <$>
      (simulateQ ctxRandomOracle (ctxSeal setup.source.crypto (materialKey material key)
        (materialSealInput material context plaintext))).run cache =
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((sourceSealCore setup codec (materialKey material key) (materialSealInput material context plaintext)).run
        (projectRecord key cache before)) := by
  rw [← material_core_source setup codec world stop key material context plaintext before cache domain]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro result supported
  exact congrArg (fun state => pure (result.1, state))
    (after_record_seal_source setup.source.crypto key material context plaintext before cache result supported)

private theorem record_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem record_pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- A known seal keeps its actual shared query, full World charge and allocated history, including key-byte aliases in either mode. -/
theorem record_seal_world_known {n : Nat} (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (decode : RawDecoder) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World)
    (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (material : ratchet.RatchetMaterial) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Known.Untouched (next, ctx)) :
    (simulateQ (Known.source real targetDecode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWorld decode (.known material) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto (materialKey (.known material) key)
          (materialSealInput (.known material) context plaintext))).run ctx.cache
        pure ((some result.1, afterRecordSeal (.known material) context result.1 before),
          (next + 1, Known.afterSeal ctx next (materialSealInput (.known material) context plaintext) result.1 result.2))) := by
  have sealed := Material.known_source real targetDecode crypto key decode material context plaintext next ctx untouched
  dsimp only [StateT.run] at sealed
  simp only [recordSealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, record_bind_apply, record_pure_apply]
  rw [sealed]
  simp only [bind_assoc, pure_bind]
  rfl

/-- A locally fresh selected nonce retains the actual seal, original full World charge and complete selected history. -/
theorem record_seal_world_hidden_fresh {n : Nat} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (fresh : nonce ∉ ctx.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWorld decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key ⟨nonce, context, plaintext⟩)).run ctx.cache
        pure ((some result.1, afterRecordSeal (.hidden nonce) context result.1 before),
          (next, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
            ⟨nonce, context, plaintext⟩ result.1 result.2))) := by
  have sealed := Material.hidden_fresh decode crypto key nonce context plaintext next ctx fresh
  dsimp only [StateT.run] at sealed
  simp only [recordSealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, record_bind_apply, record_pure_apply]
  rw [sealed]
  simp only [bind_assoc, pure_bind]

/-- The original selected component nonce refusal does not invent a native charge, hash, draw or source poststate. -/
theorem record_seal_world_hidden_repeat {n : Nat} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (nonce : CtxNonce) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (used : nonce ∈ ctx.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWorld decode (.hidden nonce) context plaintext).run before))).run (next, ctx) =
      pure ((none, before), (next, ctx)) := by
  have sealed := Material.hidden_repeat decode crypto key nonce context plaintext next ctx used
  dsimp only [StateT.run] at sealed
  simp only [recordSealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, record_bind_apply, record_pure_apply]
  rw [sealed]
  simp only [pure_bind]


/-- Actual real supported records derive their exact returned-tag cache domain, including hits and aliases. -/
theorem record_seal_domain (crypto : Pqxdh.Crypto) (key : CtxKey) (material : Slot)
    (context : CtxRecordContext) (plaintext : List UInt8) (cut : Cache.Cut) (cache : CtxRO.QueryCache)
    (domain : Cache.Domain key cut cache) (result : CtxRomRecord × CtxRO.QueryCache)
    (supported : result ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal crypto (materialKey material key) (materialSealInput material context plaintext))).run cache)) :
    Cache.Domain key (Cache.touch cut (recordSealAddress material context result.1.tag)) result.2 := by
  have address := record_seal_address_source crypto key material context plaintext cache result supported
  have newer := material_seal_domain crypto key material context plaintext cut cache domain result supported
  intro query
  simpa only [Cache.touch, address] using newer query

/-- New accounting metadata depends only on the returned tag, while the actual record reply is retained separately in full. -/
theorem after_record_seal_tag {n : Nat} (material : Slot) (context : CtxRecordContext)
    (first second : CtxRomRecord) (before : RecordState n) (same : first.tag = second.tag) :
    afterRecordSeal material context first before = afterRecordSeal material context second before := by
  simp only [afterRecordSeal, same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialNonce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.materialNonce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealAddress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterRecordSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterRecordSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_address_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_address_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_record_seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_record_seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_material_core_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_material_core_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_world_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_world_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_world_hidden_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_world_hidden_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_world_hidden_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_world_hidden_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_domain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_record_seal_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_record_seal_tag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealWorld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.sealingCall,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterRecordSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealWorld excludes [
  _root_.Pqxdh.Crypto.aeadSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_material_core_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_record_seal_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_core_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_domain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_address_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_seal_domain]

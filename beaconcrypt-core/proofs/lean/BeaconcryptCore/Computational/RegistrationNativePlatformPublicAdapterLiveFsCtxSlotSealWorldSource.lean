-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealWorld

/-! The admitted native sealing leaf and its one actual World commitment hash use the same sampler and complete counted state as the typed CTX seal. This source-only boundary precedes the separate fallible allocator/writer and chronological marker composition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The private source boundary runs the literal native AEAD leaf followed by exactly the original charged shared hash. -/
noncomputable def sourceSealCore {n : Nat} {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (key : CtxKey) (input : CtxSealInput) :
    StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n)
      (OracleComp (CellService.Spec + unifSpec)) CtxRomRecord := fun before => do
  let sealed ← simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins
    ((PqxdhRecordLiftWorld.primitives setup codec (.inr (.inl
      ⟨key.toList, input.nonce.toList, input.context.ad.bytes, input.plaintext⟩))).run before.primitive)
  let base := setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext
  let hashed ← (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH
    (.inr (.hash (outerInput key input.nonce input.context base.2)))).run {before with primitive := sealed.2}
  pure (⟨base.1, base.2, setup.source.crypto.aeadSeal_tag_length _ _ _ _, hashed.1⟩, hashed.2)

private theorem source_core_run {n : Nat} {I KemSK Reader Response : Type} {base : OracleSpec I}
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

private theorem source_ctx_seal_run (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput)
    (cache : CtxRO.QueryCache) :
    (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run cache =
      (fun result => (⟨(crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).1,
        (crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2,
        crypto.aeadSeal_tag_length _ _ _ _, result.1⟩, result.2)) <$>
      (ctxRandomOracle ((), outerInput key input.nonce input.context
        (crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2)).run cache := by
  rw [ctxSeal, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp]

/-- At the admitted typed boundary, one CTX seal projects to the literal native AEAD and one original charged hash with complete World state. -/
theorem material_core_source {n : Nat} {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : Direction → Nat) (key : CtxKey)
    (material : RawCtxSelectedMessageKey.Slot) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : RecordState n) (cache : CtxRO.QueryCache) (domain : Cache.Domain key before.primitive.2 cache) :
    (fun result => (result.1, projectRecord key result.2
      (afterMaterialSeal setup.source.crypto material context plaintext before))) <$>
      (simulateQ ctxRandomOracle (ctxSeal setup.source.crypto (materialKey material key)
        (materialSealInput material context plaintext))).run cache =
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((sourceSealCore setup codec (materialKey material key) (materialSealInput material context plaintext)).run
        (projectRecord key cache before)) := by
  have current := Cache.restrict_current key before.primitive.2 cache domain
  have cacheCurrent : (projectRecord key cache before).primitive.2 = cache := by
    simp only [projectRecord, current]
  rw [source_core_run, source_ctx_seal_run, cacheCurrent]
  simp only [Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  let record : CtxRomRecord :=
    ⟨(setup.source.crypto.aeadSeal (materialKey material key).toList
        (materialSealInput material context plaintext).nonce.toList context.ad.bytes plaintext).1,
      (setup.source.crypto.aeadSeal (materialKey material key).toList
        (materialSealInput material context plaintext).nonce.toList context.ad.bytes plaintext).2,
      setup.source.crypto.aeadSeal_tag_length _ _ _ _, raw.1⟩
  have reached : (record, raw.2) ∈ support ((simulateQ ctxRandomOracle
      (ctxSeal setup.source.crypto (materialKey material key) (materialSealInput material context plaintext))).run cache) := by
    rw [source_ctx_seal_run, support_map]
    exact ⟨raw, supported, rfl⟩
  have restored := after_material_seal_source setup.source.crypto key material context plaintext before cache domain
    (record, raw.2) reached
  simpa only [materialSealAddress, materialSealInput, record] using congrArg
    (fun state => (pure (record, state) : ProbComp (CtxRomRecord × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n))) restored

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sourceSealCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sourceSealCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_core_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_core_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sourceSealCore includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.primitives,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.material_core_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_material_seal_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source]

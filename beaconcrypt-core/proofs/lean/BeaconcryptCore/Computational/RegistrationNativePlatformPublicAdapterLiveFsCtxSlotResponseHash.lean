-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotHashPrefix

/-! Response authentication uses the original World hash after its original effect-class charge. The complete current Word and every old receipt retain their own cache cuts and source coordinates. Local prefix facts are derived by the initialized controller, without a caller body or poststate certificate. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Response hashing preserves its original charge-before-hash callback order. -/
noncomputable def responseHash (bytes : Pqxdh.Bytes) : ServiceM n source P KemSK CtxDigest :=
  worldWork (effects (.inr (.hash bytes)))

private theorem response_hash_run (bytes : Pqxdh.Bytes) (before : State n source P KemSK) :
    (responseHash bytes).run before =
      (hashWord bytes).run (replaceRecord
        (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before) := by
  rw [responseHash, hashWord, world_work_run, world_work_run]
  rfl

private theorem source_response_hash_run (bytes : Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.hash bytes)))).run before =
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH (.hash bytes))).run
      (replaceSourceRecord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH
        (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before) := by
  rw [source_world_work_run, source_world_work_run]
  rfl

private theorem charge_state_source (kind : EffectKind) (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : State n source P KemSK) :
    projectState key cache (replaceRecord (chargeKind kind before.1.1.server.world.world) before) =
      replaceSourceRecord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH kind
        (projectState key cache before).1.1.server.world.world) (projectState key cache before) := rfl

/-- A pre-callback effect charge retains every cache/history invariant and derives the changed counter locality. -/
theorem charge_state_prefix (kind : EffectKind) (key : CtxKey)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    PrefixInv key ctx (replaceRecord (chargeKind kind before.1.1.server.world.world) before) :=
  ⟨held.1, held.2.1,
    ⟨charge_kind_local key kind before.1.1.server.world.world held.2.2.1.1, held.2.2.1.2⟩,
    held.2.2.2⟩

/-- The actual charged response hash retains full source state and the same one shared-ROM query. -/
theorem response_hash_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((responseHash bytes).run before))).run ctx =
    (fun result => (result, (ctx.1, Known.afterHash bytes ctx.2 result.2.1.1.server.world.world.primitive.2))) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.hash bytes)))).run
            (projectState key ctx.2.cache before)) := by
  rw [response_hash_run, source_response_hash_run, ← charge_state_source]
  exact hash_word_source real decode ctxCrypto key crypto world stop direction ordinal bytes
    (replaceRecord (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before)
    ctx held.1 held.2.1 held.2.2.1.2

/-- Actual response hashing derives complete post-prefix facts from the same charged query's support. -/
theorem response_hash_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (CtxDigest × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((responseHash bytes).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  exact hash_word_prefix real decode ctxCrypto key crypto world stop direction ordinal bytes
    (replaceRecord (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before)
    ctx (charge_state_prefix _ key before ctx held) result
    (by simpa only [response_hash_run] using supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.responseHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.responseHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.responseHash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.publicHash]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hash_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix]

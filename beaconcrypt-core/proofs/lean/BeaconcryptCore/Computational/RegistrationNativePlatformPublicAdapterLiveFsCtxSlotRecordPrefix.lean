-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotRecordState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPrefix

/-! Actual returned-record sealing preserves the initialized current domain, all historical cuts, complete private counter/marker locality and future known histories. Real supported records supply the exact tag-based domain internally; selected nonce refusal is handled inside the step. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Freezing the old table before the actual seal/hash bill makes every counter local at the new actual cut. -/
theorem record_seal_counter_local {n : Nat} (key : CtxKey) (material : Slot)
    (context : CtxRecordContext) (record : CtxRomRecord) (before : RecordState n) :
    RecordLocal key (afterRecordSeal material context record before) :=
  Cache.local_restrict (A := PqxdhRecordLiftWorld.Counts) key before.primitive.2
    (Cache.touch before.primitive.2 (recordSealAddress material context record.tag))
    (fun key cache =>
      let counts := before.primitive.1 key cache
      { counts with
        uniform := counts.uniform + Known.hashBill (recordSealAddress material context record.tag key).2 cache
        native := Function.update counts.native RawCtxMixedOwner.CallKind.sealing (counts.native .sealing + 1)
        effects := Function.update counts.effects PqxdhRecordLiftInterface.EffectKind.hash (counts.effects .hash + 1) })
    (Cache.below_touch key before.primitive.2 (recordSealAddress material context record.tag))

/-- The actual current-only World replacement retains complete native counter and passive-marker locality. -/
theorem replace_record_seal_native_local {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : Slot) (context : CtxRecordContext) (record : CtxRomRecord)
    (before : State n source P KemSK) (held : NativeLocal key before.1.1) :
    NativeLocal key (replaceRecord
      (afterRecordSeal material context record before.1.1.server.world.world) before).1.1 :=
  ⟨record_seal_counter_local key material context record before.1.1.server.world.world,
    Cache.local_mono key before.1.1.server.world.world.primitive.2
      (Cache.touch before.1.1.server.world.world.primitive.2 (recordSealAddress material context record.tag))
      before.1.1.server.world.recordRequests
      (Cache.below_touch key before.1.1.server.world.world.primitive.2 (recordSealAddress material context record.tag)) held.2⟩

private theorem record_call_untouched (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {A : Type} (work : OracleComp Known.Spec A) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : Known.Untouched before)
    (result : A × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode crypto key) work).run before)) :
    Known.Untouched result.2 :=
  simulateQ_run_preserves_inv_of_query (Known.source true decode crypto key) Known.Untouched
    (Known.source_preserves true decode crypto key) work before held result supported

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

/-- Every supported actual seal derives its complete post-prefix invariant, including component refusal, with no nonce-freshness or postcondition premise. -/
theorem record_seal_word_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : (Option CtxRomRecord × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordSealWord decode material context plaintext).run before))).run (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  have untouched := record_call_untouched decode crypto key
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((recordSealWord decode material context plaintext).run before)) (next, ctx) held.2.2.2 result supported
  cases material with
  | known value =>
      rw [record_seal_word_known_run true decode crypto key decode kdf world stop direction ordinal value context plaintext
        before next ctx held.2.2.2] at supported
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact record_prefix_finish crypto key (.known value) context plaintext before (next, ctx) _ held raw reached rfl untouched
  | hidden nonce =>
      by_cases used : nonce ∈ ctx.selected.1.usedNonces
      · rw [record_seal_word_hidden_repeat_run decode crypto key kdf world stop direction ordinal nonce context plaintext
          before next ctx used, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
      · rw [record_seal_word_hidden_fresh_run decode crypto key kdf world stop direction ordinal nonce context plaintext
          before next ctx used] at supported
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
        obtain ⟨raw, reached, rfl⟩ := supported
        exact record_prefix_finish crypto key (.hidden nonce) context plaintext before (next, ctx) _ held raw reached rfl untouched

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_counter_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_counter_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_seal_native_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_seal_native_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_known_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_hidden_fresh_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_hidden_repeat_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_domain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source_preserves]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_counter_local includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_restrict]

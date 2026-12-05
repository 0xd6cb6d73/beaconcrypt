-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconAgreementLenses

/-! Beacon agreement coins retain their original effect precharge, counted ambient draw and reached current-only native mask. The complete provider, permanent receipts, root cache and CTX state remain in the same computation; no root or other sampler is substituted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private def maskAgreementWord (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def maskNativeAgreementWord
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

private theorem agreement_mask_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (maskAgreementWord before) = maskNativeAgreementWord (projectState key cache before) := rfl

private theorem agreement_finish_run {A : Type} (work : ServiceM n source P KemSK A)
    (before : State n source P KemSK) :
    (finishNative work).run before = (fun result => (result.1, maskAgreementWord result.2)) <$> work.run before := rfl

private theorem agreement_native_finish_run {A : Type}
    (work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH work).run before =
      (fun result => (result.1, maskNativeAgreementWord result.2)) <$> work.run before := rfl

/-- Each actual Beacon classical coin query retains the original one effect precharge, counted draw and post-callback current-only mask. -/
noncomputable def beaconCoins : QueryImpl unifSpec (ServiceM n source P KemSK) :=
  fun query => World.maskedQueries (.inl query)

/-- A Beacon agreement coin restores the complete original reached Word together with unchanged CTX; only the local incoming prefix is used. -/
theorem beacon_coins_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : unifSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((beaconCoins query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH query).run
            (projectState key ctx.2.cache before)) := by
  have law := effects_word_source decode ctxCrypto key crypto world stop direction ordinal (.inl query) before ctx held
  have mapped := congrArg (fun work => (fun result => ((result.1.1, maskNativeAgreementWord result.1.2), result.2)) <$> work) law
  simpa only [beaconCoins, World.maskedQueries, World.queries, agreement_finish_run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH,
    agreement_native_finish_run, StateT.run_map, simulateQ_map, Functor.map_map,
    agreement_mask_source, afterEffect, EnvEffects, OracleSpec.Range, OracleSpec.add_apply_inl] using mapped

private def coinCharged (query : unifSpec.Domain) (before : State n source P KemSK) : State n source P KemSK :=
  replaceRecord (chargeKind (effectKind (n := n) (.inl query)) before.1.1.server.world.world) before

private theorem coin_unmasked_run (query : unifSpec.Domain) (before : State n source P KemSK) :
    (worldWork (effects (.inl query))).run before =
      (sampledWord (unifSpec.query query : ProbComp _)).run (coinCharged query before) := by
  rw [world_work_run, sampledWord, world_work_run]
  rfl

/-- Actual Beacon coin sampling keeps the original bill and effect precharge, masks only reached current uniform, and retains the full CTX state. -/
theorem beacon_coins_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : unifSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((beaconCoins query).run before))).run ctx =
      (fun result => ((result.1, maskAgreementWord
        (replaceRecord (addUniform (coinCharged query before).1.1.server.world.world result.2)
          (coinCharged query before))), ctx)) <$>
        (simulateQ PqxdhRecordLiftWorld.countCoin (unifSpec.query query : ProbComp _)).run 0 := by
  rw [beaconCoins, World.maskedQueries, World.queries, agreement_finish_run, coin_unmasked_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [sampled_word_run]
  simp only [Functor.map_map]

/-- Each actual reached Beacon coin preserves every complete current and historical prefix field using its same supported World callback. -/
theorem beacon_coins_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : unifSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (unifSpec.Range query × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((beaconCoins query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  have actual : (result.1.1, (result.1.2, result.2)) ∈ support
      ((interpret decode ctxCrypto key crypto world stop direction ordinal World.maskedQueries (.inl query)).run
        (before, ctx)) := by
    rw [interpret_query_run, support_map]
    exact ⟨result, supported, rfl⟩
  exact World.masked_query_prefix decode ctxCrypto key crypto world stop direction ordinal
    (.inl query) before ctx held _ actual

/-- Actual Beacon coins retain the full CTX and current ROM cut; only their genuine counted/effect fields and current mask can change. -/
theorem beacon_coins_frame
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : unifSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (unifSpec.Range query × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((beaconCoins query).run before))).run ctx)) :
    result.2 = ctx ∧ result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  rw [beacon_coins_run, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact ⟨rfl, rfl⟩

private theorem coin_bind_run {A B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ServiceM n source P KemSK A) (next : A → ServiceM n source P KemSK B)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((work >>= next).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal) (work.run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((next result.1.1).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

/-- Every adaptive Beacon coin program restores the complete original Word and unchanged CTX using the same supported head at each continuation. -/
theorem beacon_coins_program_source {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp unifSpec A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ beaconCoins work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH work).run
            (projectState key ctx.2.cache before)) := by
  induction work using OracleComp.inductionOn generalizing before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [coin_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((beaconCoins query).run before))).run ctx
      let next : ((unifSpec.Range query × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) →
          ProbComp ((A × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
            (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) := fun actual =>
        (fun result => (result, actual.2)) <$>
          simulateQ (CellService.impl crypto world stop + CellService.coins)
            ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH
              (continuation actual.1.1)).run actual.1.2)
      have headSource := beacon_coins_source decode ctxCrypto key crypto world stop direction ordinal query before ctx held
      calc
        _ = ((fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result supported
          exact ih result.1.1 result.1.2 result.2
            (beacon_coins_prefix decode ctxCrypto key crypto world stop direction ordinal query before ctx held result supported)
        _ = _ := by
          rw [headSource]
          simp only [next, bind_map_left, StateT.run_bind, simulateQ_bind, map_bind]

/-- Every adaptive Beacon coin program internally preserves the complete prefix, CTX and current ROM cut at the same supported run. -/
theorem beacon_coins_program_prefix {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp unifSpec A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ beaconCoins work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 ∧ result.2 = ctx ∧
      result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  induction work using OracleComp.inductionOn generalizing before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact ⟨held, rfl, rfl⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [coin_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have nextInv := beacon_coins_prefix decode ctxCrypto key crypto world stop direction ordinal
        query before ctx held head reached
      have frame := beacon_coins_frame decode ctxCrypto key crypto world stop direction ordinal
        query before ctx head reached
      have tail := ih head.1.1 head.1.2 head.2 nextInv result continued
      exact ⟨tail.1, tail.2.1.trans frame.1, tail.2.2.trans frame.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconCoins excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconCoinsH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_prefix,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_coins_frame]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSampledWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialAllocationSource

/-! Actual ambient cells, full platform state and counted World probability work retain the original samplers, offsets and complete reached Word under component mode. Platform coins remain uncharged by World counters. All CTX histories/cache are retained, and supported post-prefix facts are derived from actual results without a caller whole-body or poststate certificate. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private theorem state_map_apply {Value Next S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : Value → Next) (work : StateT S m Value) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem pure_apply {Value S : Type} {m : Type → Type} [Monad m]
    (value : Value) (before : S) : (pure value : StateT S m Value) before = pure (value, before) := rfl

private theorem platform_work_run {Value : Type} (work : StateT P ProbComp Value) (before : State n source P KemSK) :
    (platformWork work).run before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

/-- Original cell/coin work preserves the entire actual CTX compiler state in component mode. -/
theorem source_cells (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) {A : Type}
    (work : OracleComp (Spec + unifSpec) A) (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (simulateQ cellQueries work))).run before =
      (fun value => (value, before)) <$>
        simulateQ (implementation crypto world stop direction ordinal + CellService.coins) work := by
  rw [evaluate_cells, coin_program_source]

/-- In component mode the actual compiled platform program retains every CTX coordinate and full Word while committing its actual returned P. -/
theorem slot_platform_run {A : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT P ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((platformWork work).run before))).run ctx =
      (fun result => ((result.1, commitPlatform result.2 before), ctx)) <$> (work.run before.1.1.platform) := by
  rw [platform_work_run]
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map]
  rw [coin_program_source]
  simp only [Functor.map_map]


/-- Actual platform work restores the original full Word from the same returned P and keeps every CTX coordinate unchanged. -/
theorem platform_work_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT P ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((platformWork work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work).run
            (projectState key ctx.2.cache before)) := by
  rw [slot_platform_run, Initial.native_platform_run]
  simp only [Functor.map_map, commit_platform_source]
  rfl

/-- Every supported actual platform callback derives its complete post-prefix from the returned P, with no new query or mask. -/
theorem platform_work_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT P ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((platformWork work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [slot_platform_run, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact commit_platform_prefix key ctx raw.2 before held

/-- Every actual sampled World callback retains its reply, full World and all CTX histories/cache. -/
theorem sampled_source {n : Nat} {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampled work).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH work).run
          (projectRecord key ctx.2.cache before)) := by
  simp only [sampled, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    original_coins_source, Functor.map_map, state_map_apply]
  have forwarded := coin_program_source decode ctxCrypto key
    ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0) ctx
  dsimp only [StateT.run] at forwarded
  rw [forwarded]
  have shifted := RegistrationNativePlatformCtxBackend.count_shift work
    (projectRecord key ctx.2.cache before).primitive.1.uniform 0
  simp only [Nat.add_zero, StateT.run] at shifted
  rw [← shifted]
  simp only [Functor.map_map, Prod.map_def, id_eq, add_uniform_source]

/-- Component mode retains the original sampled reply, uniform offset and complete Word/CTX state. -/
theorem sampled_word_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampledWord work).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH work)).run
            (projectState key ctx.2.cache before)) := by
  rw [sampledWord, world_work_run, source_world_work_run]
  simp only [sampled, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    original_coins_source, Functor.map_map, state_map_apply]
  have forwarded := coin_program_source decode ctxCrypto key
    ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0) ctx
  dsimp only [StateT.run] at forwarded
  rw [forwarded]
  have shifted := RegistrationNativePlatformCtxBackend.count_shift work
    (projectState key ctx.2.cache before).1.1.server.world.world.primitive.1.uniform 0
  simp only [Nat.add_zero, StateT.run] at shifted
  rw [← shifted]
  simp only [Functor.map_map, Prod.map_def, id_eq]
  rfl

/-- Actual counted sampling retains the entire CTX state and adds only its reached bill to the current World. -/
theorem sampled_word_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampledWord work).run before))).run ctx =
      (fun result => ((result.1, replaceRecord (addUniform before.1.1.server.world.world result.2) before), ctx)) <$>
        (simulateQ PqxdhRecordLiftWorld.countCoin work).run 0 := by
  rw [sampledWord, world_work_run]
  simp only [sampled, StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    state_map_apply, Functor.map_map]
  simpa only [StateT.run, Functor.map_map] using congrArg
    (fun actual => (fun result : (A × Nat) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      ((result.1.1, replaceRecord (addUniform before.1.1.server.world.world result.1.2) before), result.2)) <$> actual)
    (coin_program_source decode ctxCrypto key
      ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0) ctx)

/-- Every supported actual counted callback preserves the internally initialized full prefix invariant. -/
theorem sampled_word_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampledWord work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [sampled_word_run, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact ⟨held.1, held.2.1,
    ⟨add_uniform_local key before.1.1.server.world.world raw.2 held.2.2.1.1, held.2.2.1.2⟩,
    held.2.2.2⟩

/-- Actual Get performs its original current-only mask and restores the complete returned Native/Word without touching any CTX history. -/
theorem get_native_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((projectNative key result.2.2.cache result.1.1,
      projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) (getNative.run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH.run (projectState key ctx.2.cache before)) := by
  rw [get_native_run]
  simp only [simulateQ_pure, map_pure,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
    StateT.run, pure_apply, projectState, projectWord, mask_native_source]

/-- Actual Put commits only its supplied current Native and original mask, keeping every incoming provider/receipt/root and CTX coordinate. -/
theorem put_native_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (after : Native n source P) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((putNative after).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH (projectNative key ctx.2.cache after)).run
            (projectState key ctx.2.cache before)) := by
  rw [put_native_run]
  simp only [simulateQ_pure, map_pure,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
    StateT.run, pure_apply, projectState, projectWord, mask_native_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.slot_platform_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.slot_platform_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.get_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.get_native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.put_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.put_native_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.slot_platform_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_platform_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.slot_platform_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformCtxBackend.count_shift]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.add_uniform_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.get_native_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched]

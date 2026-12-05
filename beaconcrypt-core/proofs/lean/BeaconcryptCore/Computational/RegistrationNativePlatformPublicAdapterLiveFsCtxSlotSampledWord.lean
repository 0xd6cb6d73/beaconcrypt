-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotWorldCoins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPrefix

/-! The original counted probabilistic World callback retains the complete current Native, every historical receipt, provider and root cache. It forwards the same work once, with its exact uniform bill, and does not alter the shared cache or either CTX history. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private theorem sampled_word_state_map_apply {B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Run the actual counted probabilistic callback once in the complete reached Word. -/
noncomputable def sampledWord (work : ProbComp A) : ServiceM n source P KemSK A := worldWork (sampled work)

/-- Both CTX modes retain the original sampled reply, uniform offset and complete Word/CTX state. -/
theorem sampled_word_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampledWord work).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH work)).run
            (projectState key ctx.2.cache before)) := by
  rw [sampledWord, world_work_run, source_world_work_run]
  simp only [sampled, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    original_coins_source, Functor.map_map, sampled_word_state_map_apply]
  have forwarded := Known.coin_program_source real decode ctxCrypto key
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
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampledWord work).run before))).run ctx =
      (fun result => ((result.1, replaceRecord (addUniform before.1.1.server.world.world result.2) before), ctx)) <$>
        (simulateQ PqxdhRecordLiftWorld.countCoin work).run 0 := by
  rw [sampledWord, world_work_run]
  simp only [sampled, StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    sampled_word_state_map_apply, Functor.map_map]
  simpa only [StateT.run, Functor.map_map] using congrArg
    (fun actual => (fun result : (A × Nat) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      ((result.1.1, replaceRecord (addUniform before.1.1.server.world.world result.1.2) before), result.2)) <$> actual)
    (Known.coin_program_source real decode ctxCrypto key
      ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0) ctx)

/-- Every supported actual counted callback preserves the internally initialized full prefix invariant. -/
theorem sampled_word_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampledWord work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [sampled_word_run, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact ⟨held.1, held.2.1,
    ⟨add_uniform_local key before.1.1.server.world.world raw.2 held.2.2.1.1, held.2.2.1.2⟩,
    held.2.2.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampledWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampledWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampledWord excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformCtxBackend.count_shift,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.add_uniform_local]

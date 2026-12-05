-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformCtxBackend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordEffects

/-! The actual World sampler forwards the original probabilistic program and retains its exact native uniform bill. Source interpretation restores the previous uniform offset while keeping every World field and the entire selected/known CTX state unchanged. Platform and provider coins remain separately uncounted exactly as in the original callbacks. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem world_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Add the actual uniform bill without changing cache domains or either native/effect count function. -/
def addUniform {n : Nat} (before : RecordState n) (bill : Nat) : RecordState n :=
  { before with primitive := ((fun key cache =>
      { before.primitive.1 key cache with uniform := (before.primitive.1 key cache).uniform + bill }),
      before.primitive.2) }

/-- The original World probabilistic program is forwarded once and counts only its own actual draws. -/
noncomputable def sampled {n : Nat} {A : Type} (work : ProbComp A) :
    StateT (RecordState n) (OracleComp ServiceSpec) A := fun before => do
  let result ← simulateQ ctxQueries (simulateQ Known.coin
    ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0))
  pure (result.1, addUniform before result.2)

/-- Restoring a billed World changes only its complete original uniform coordinate. -/
theorem add_uniform_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RecordState n) (bill : Nat) :
    projectRecord key cache (addUniform before bill) =
      { projectRecord key cache before with primitive :=
        ({ (projectRecord key cache before).primitive.1 with
          uniform := (projectRecord key cache before).primitive.1.uniform + bill },
          (projectRecord key cache before).primitive.2) } := rfl

/-- Every actual sampled World callback retains its reply, full World and all CTX histories/cache. -/
theorem sampled_source {n : Nat} {A : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ProbComp A) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((sampled work).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH work).run
          (projectRecord key ctx.2.cache before)) := by
  simp only [sampled, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH,
    StateT.run, bind_pure_comp, simulateQ_map, evaluate_ctx,
    original_coins_source, Functor.map_map, world_state_map_apply]
  have forwarded := Known.coin_program_source real decode ctxCrypto key
    ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0) ctx
  dsimp only [StateT.run] at forwarded
  rw [forwarded]
  have shifted := RegistrationNativePlatformCtxBackend.count_shift work
    (projectRecord key ctx.2.cache before).primitive.1.uniform 0
  simp only [Nat.add_zero, StateT.run] at shifted
  rw [← shifted]
  simp only [Functor.map_map, Prod.map_def, id_eq, add_uniform_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.addUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.addUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.add_uniform_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.add_uniform_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformCtxBackend.count_shift,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordOpening

/-! The all-input ordinary Slot opening restores the exact original native reply/frame and complete reached Word using the SAME raw ROM result. Final CTX is explicitly erased in this native marginal; actual changing CTX and full supported Prefix remain separately retained by the preceding run/preservation laws. No parser, nonce, successful reply or source certificate is supplied by a caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- Every raw Slot opening restores the original complete native Word/frame marginal, including no-query rejection, SAME hash effects and conditional entered AEAD charge even on None. All actual parser/cache/frame facts are internal; only incoming local Prefix remains. -/
theorem opening_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal) (((opening input).run past).run before))).run ctx =
      simulateQ (CellService.impl kdf world stop + CellService.coins)
        (((nativeOpening setup codec reserve
          (RawCtxInterpretedArguments.toOpenInput
            (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input))).run past).run
              (projectState key ctx.2.cache before)) := by
  have current : (projectState key ctx.2.cache before).1.1.server.world.world.primitive.2 = ctx.2.cache := by
    change Cache.restrict key before.1.1.server.world.world.primitive.2 ctx.2.cache = ctx.2.cache
    exact Cache.restrict_current key _ _ held.1
  rw [opening_run, native_opening_run, current]
  dsimp only [RawCtxInterpretedArguments.mapInput, RawCtxInterpretedArguments.toOpenInput]
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none =>
      rw [opening_word_rejected input (Or.inl parsed)]
      simp only [StateT.run_pure, simulateQ_pure, map_pure]
  | some slices =>
      by_cases width : input.context.associatedData.length = 151
      · simp only [width, ite_true]
        rw [opening_word_run, opening_world_run key input slices parsed width]
        dsimp only [RawCtxInterpretedArguments.mapInput, RawCtxInterpretedArguments.toOpenInput]
        rw [raw_open_address_source key input slices width]
        simp only [Functor.map_map]
        rw [← bind_pure_comp, ← bind_pure_comp]
        apply bind_congr_of_forall_mem_support
        intro raw reached
        have newer := after_raw_open_domain key before.1.1.server.world.world ctx.2.cache input slices width held.1 raw reached
        have extension := (MldsaSharedAuthentication.query_cached
          (rawOpenAddress input slices width key).2 ctx.2.cache raw reached).1
        have frame := replace_record_source key ctx.2.cache raw.2
          (afterRawOpening before.1.1.server.world.world input slices width) before
            held.1 newer held.2.1 extension held.2.2.1.2
        rw [after_raw_open_source key before.1.1.server.world.world ctx.2.cache input slices width held.1 raw reached] at frame
        have sameCache : (RawCtxSelectedMessageOpening.retain ctx.1 input.material ctx.2
            (RawCtxCanonicalOpening.afterOpening
              (AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry ctx.1 input.material ctx.2))
              (RawCtxCanonicalOpening.selectedTarget
                ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩ slices parsed width)
              raw.2)).cache = raw.2 := by
          rcases input with ⟨material, sequence, context⟩
          cases material <;> rfl
        simp only [sameCache]
        rw [frame]
        have bill := congrArg (Known.hashBill (rawOpenAddress input slices width key).2) current.symm
        by_cases matched : raw.1.toList = slices.commitment
        · simp only [matched, ite_true]
          rw [bill]
          rfl
        · simp only [matched, ite_false]
          rw [bill]
          rfl
      · rw [opening_word_rejected input (Or.inr width)]
        simp only [StateT.run_pure, simulateQ_pure, map_pure, width, ite_false]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_source includes [
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_current]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_rejected,
  OracleComp.bind_congr_of_forall_mem_support]

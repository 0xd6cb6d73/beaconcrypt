-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordSealing

/-! Complete ordinary raw sealing is compared with the original native callback using the SAME reached seal/hash/writer states. The source projection retains the entire native Word and frame reply; actual combined Prefix is supplied separately by the concrete wrapper. No caller AD width, nonce freshness, reply or body-source certificate is introduced. -/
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

private def sealedNative (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with
      uniform := record.primitive.1.uniform + Known.hashBill bytes record.primitive.2
      native := (Function.update
        (Function.update record.primitive.1.native RawCtxMixedOwner.CallKind.sealing
          (record.primitive.1.native .sealing + 1))
        RawCtxMixedOwner.CallKind.hash (record.primitive.1.native .hash + 1))}, cache)} before

private theorem writer_marginal
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((writer reserve frame).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((nativeWriter setup codec reserve frame).run past).run (projectState key ctx.2.cache before)) := by
  have law := writer_source setup codec decode setup.source.crypto key setup.source world stop direction ordinal
    reserve frame past before ctx
  simpa only [Functor.map_map, id_map'] using congrArg (fun work => Prod.fst <$> work) law

private theorem native_sealing_typed
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (admitted : input.context.associatedData.length = 151)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (world : CellService.World) (stop : Direction → Nat) :
    let key := RawCtxCanonicalSeal.sourceKey input
    let typed := RawCtxCanonicalSeal.sourceInput input admitted
    let sealed := setup.source.crypto.aeadSeal key.toList typed.nonce.toList typed.context.ad.bytes typed.plaintext
    let bytes := outerInput key typed.nonce typed.context sealed.2
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((nativeSealing setup codec reserve input).run past).run before) = (do
      let raw ← (ctxRandomOracle ((), bytes)).run before.1.1.server.world.world.primitive.2
      let record : CtxRomRecord := ⟨sealed.1, sealed.2, setup.source.crypto.aeadSeal_tag_length _ _ _ _, raw.1⟩
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((nativeWriter setup codec reserve (RawCtxCanonicalSeal.recordFrame input record)).run past).run
          (sealedNative bytes raw.2 before))) := by
  exact native_sealing_admitted setup codec reserve input admitted past before setup.source world stop

private noncomputable def nativeSealTail
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World) (stop : Direction → Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (head : Option CtxRomRecord × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ProbComp ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :=
  match head.1 with
  | none => pure ((none, past), head.2)
  | some record => simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((nativeWriter setup codec reserve ⟨input.sequence, input.context.senderId, record.encode⟩).run past).run head.2)

private theorem sealing_projected_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((sealing decode reserve input).run past).run before))).run ctx =
      if admitted : input.context.associatedData.length = 151 then
        ((fun head => (head.1.1, projectState key head.2.2.cache head.1.2)) <$>
          (simulateQ (Component.source decode setup.source.crypto key)
            (simulateQ (evaluateCells setup.source world stop direction ordinal)
              ((rawSealWord decode input.material (rawSealContext input.sequence input.context admitted)
                input.context.plaintext).run before))).run ctx) >>=
          nativeSealTail setup codec reserve world stop input past
      else pure ((none, past), projectState key ctx.2.cache (chargeNative .sealing before)) := by
  classical
  rw [sealing_run]
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [dite_eq_left admitted, map_bind, bind_map_left]
    apply bind_congr
    intro head
    cases reply : head.1.1 with
    | none => simp only [map_pure, nativeSealTail]
    | some record =>
        simpa only [reply, nativeSealTail] using
          writer_marginal setup codec decode key world stop direction ordinal reserve
            ⟨input.sequence, input.context.senderId, record.encode⟩ past head.1.2 head.2
  · simp only [dite_eq_right admitted, map_pure]

private theorem raw_seal_head_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    let actualKey := materialKey material key
    let input := materialSealInput material context plaintext
    let sealed := setup.source.crypto.aeadSeal actualKey.toList input.nonce.toList context.ad.bytes plaintext
    let bytes := outerInput actualKey input.nonce context sealed.2
    (fun head => (head.1.1, projectState key head.2.2.cache head.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((rawSealWord decode material context plaintext).run before))).run ctx =
      (fun raw => (some (⟨sealed.1, sealed.2, setup.source.crypto.aeadSeal_tag_length _ _ _ _, raw.1⟩ : CtxRomRecord),
        sealedNative bytes raw.2 (projectState key ctx.2.cache before))) <$>
          (ctxRandomOracle ((), bytes)).run ctx.2.cache := by
  have law := raw_seal_word_source setup codec decode key world stop direction ordinal
    material context plaintext before ctx held
  have mapped := congrArg (fun work => Prod.fst <$> work) law
  simp only [Functor.map_map] at mapped
  refine mapped.trans ?_
  congr 1

/-- The actual all-input raw Slot callback restores the COMPLETE original native Word and frame reply at the SAME actual reached states, under only incoming local Prefix. AD refusal, aliases, all nonces and every returned writer/P outcome are internal cases; final CTX is erased by this marginal and preservation is separately combined. -/
theorem sealing_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((sealing decode reserve input).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((nativeSealing setup codec reserve
          ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩).run past).run
            (projectState key ctx.2.cache before)) := by
  classical
  rw [sealing_projected_run]
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [dite_eq_left admitted]
    rw [raw_seal_head_source setup codec decode key world stop direction ordinal input.material
      (rawSealContext input.sequence input.context admitted) input.context.plaintext before ctx held, bind_map_left]
    have actual := native_sealing_typed setup codec reserve
      ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩ admitted past
      (projectState key ctx.2.cache before) world stop
    dsimp only at actual
    have coordinates := raw_seal_input_source key input admitted
    rw [coordinates.1, coordinates.2] at actual
    have current : (projectState key ctx.2.cache before).1.1.server.world.world.primitive.2 = ctx.2.cache := by
      change Cache.restrict key before.1.1.server.world.world.primitive.2 ctx.2.cache = ctx.2.cache
      exact Cache.restrict_current key _ _ held.1
    rw [current] at actual
    rcases input with ⟨material, sequence, context⟩
    cases material <;> simpa only [nativeSealTail, materialSealInput, RawCtxCanonicalSeal.recordFrame] using actual.symm
  · simp only [dite_eq_right admitted]
    rw [native_sealing_invalid setup codec reserve
      ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩ admitted past
        (projectState key ctx.2.cache before)]
    simp only [simulateQ_pure, charge_native_source]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_source
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_admitted,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_invalid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_input_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_current]

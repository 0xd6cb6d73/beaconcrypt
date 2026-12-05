-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialWriter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialSealSource

/-! The literal initial component seal, one original commitment hash, chronological seal/hash markers and consumed-record writer restore the original counted native source at the actual reached state. Selected calls have no nonce admission; known aliases remain ordinary. Local incoming prefix facts are compiler invariants, with no body, poststate or freshness certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K I Reader Response : Type} {base : OracleSpec I}

private theorem native_core_word_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : Direction → Nat) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (plaintext : Slice U8)
    (before : State n source P KemSK) (cache : CtxRO.QueryCache)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 cache) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
        (sourceSealCore setup codec (materialKey value.material key)
          (materialSealInput value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
            (TranscriptAuthParts.absSlice plaintext)))).run (projectState key cache before)) =
      (fun result => (result.1, replaceSourceRecord
        (projectRecord key result.2 (afterRecordSeal value.material
          (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
          result.1 before.1.1.server.world.world)) (projectState key cache before))) <$>
        ((simulateQ ctxRandomOracle (ctxSeal setup.source.crypto (materialKey value.material key)
          (materialSealInput value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
            (TranscriptAuthParts.absSlice plaintext)))).run cache) := by
  rw [source_world_work_run]
  simp only [simulateQ_map]
  change (fun result => (result.1, replaceSourceRecord result.2 (projectState key cache before))) <$>
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((sourceSealCore setup codec (materialKey value.material key)
        (materialSealInput value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
          (TranscriptAuthParts.absSlice plaintext))).run
            (projectRecord key cache before.1.1.server.world.world)) = _
  rw [← record_material_core_source setup codec world stop key value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) before.1.1.server.world.world cache domain]
  simp only [Functor.map_map]

private def nativeKindState (kind : RegistrationWorldAgreement.RecordCall)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  (({before.1.1 with server := {before.1.1.server with world := {before.1.1.server.world with
    recordRequests := before.1.1.server.world.recordRequests ++ [kind]}}}, before.1.2), before.2)

private def nativeMarked (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  nativeKindState .hash (nativeKindState .seal before)

private def slotMarked (before : State n source P KemSK) : State n source P KemSK :=
  recordKindState .hash false (recordKindState .seal false before)

private theorem project_marked (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (slotMarked before) = nativeMarked (projectState key cache before) := rfl

private theorem native_kind_run (kind : RegistrationWorldAgreement.RecordCall)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH kind false).run before =
      pure ((), nativeKindState kind before) := rfl

private theorem slot_kind_run (kind : RegistrationWorldAgreement.RecordCall) (before : State n source P KemSK) :
    (recordKind kind false).run before = pure ((), recordKindState kind false before) := rfl

private theorem native_sealing_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : Direction → Nat) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (plaintext : Slice U8)
    (before : State n source P KemSK) (cache : CtxRO.QueryCache)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 cache) :
    simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((nativeSealing setup codec writer interpret key value plaintext).run (projectState key cache before)) = (do
      let result ← ((simulateQ ctxRandomOracle (ctxSeal setup.source.crypto (materialKey value.material key)
        (materialSealInput value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
          (TranscriptAuthParts.absSlice plaintext)))).run cache)
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (nativeWriter writer)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value) result.1).run
            (nativeMarked (replaceSourceRecord
              (projectRecord key result.2 (afterRecordSeal value.material
                (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
                result.1 before.1.1.server.world.world)) (projectState key cache before))))) := by
  simp only [nativeSealing, StateT.run_bind, native_kind_run, pure_bind, simulateQ_bind]
  rw [native_core_word_run setup codec world stop key value plaintext before cache domain]
  simp only [bind_map_left]
  rfl

private theorem slot_sealing_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((wordSealing decode writer value plaintext).run before))).run ctx = (do
      let sealed ← (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((recordSealWord decode value.material
            (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
            (TranscriptAuthParts.absSlice plaintext)).run before))).run ctx
      match sealed.1.1 with
      | none => pure ((none, sealed.1.2), sealed.2)
      | some record =>
          (fun result => ((some result.1.1, result.1.2), result.2)) <$>
            (simulateQ (Component.source decode ctxCrypto key)
              (simulateQ (evaluateCells kdf world stop direction ordinal)
                ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (wordWriter writer) value record).run
                  (slotMarked sealed.1.2)))).run sealed.2) := by
  simp only [wordSealing, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  apply bind_congr
  intro sealed
  cases sealed.1.1 with
  | none => simp only [StateT.run_pure, simulateQ_pure]
  | some record =>
      simp only [StateT.run_bind, slot_kind_run, pure_bind, StateT.run_map, simulateQ_map]
      rfl

private theorem sealing_source_of_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (plaintext : Slice U8)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (advance : CtxRomRecord × CtxRO.QueryCache → Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (cache_ok : ∀ result, (advance result).2.cache = result.2)
    (component : (simulateQ (Component.source decode setup.source.crypto key)
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((recordSealWord decode value.material
          (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
          (TranscriptAuthParts.absSlice plaintext)).run before))).run ctx = (do
      let result ← ((simulateQ ctxRandomOracle (ctxSeal setup.source.crypto (materialKey value.material key)
        (materialSealInput value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
          (TranscriptAuthParts.absSlice plaintext)))).run ctx.2.cache)
      pure ((some result.1, replaceRecord (afterRecordSeal value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        result.1 before.1.1.server.world.world) before), advance result))) :
    (fun result => (result.1.1.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse interpret)),
      projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordSealing decode writer value plaintext).run before))).run ctx =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((nativeSealing setup codec writer interpret key value plaintext).run (projectState key ctx.2.cache before)) := by
  rw [slot_sealing_run, component, native_sealing_run setup codec world stop key writer interpret value plaintext before ctx.2.cache held.1]
  simp only [map_bind, bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  have frame := record_seal_state_frame setup.source.crypto key value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) before ctx.2.cache held.1 held.2.1 held.2.2.1.2 raw supported
  have changed : projectState key (advance raw).2.cache
      (slotMarked (replaceRecord (afterRecordSeal value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        raw.1 before.1.1.server.world.world) before)) =
      nativeMarked (replaceSourceRecord (projectRecord key raw.2 (afterRecordSeal value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        raw.1 before.1.1.server.world.world)) (projectState key ctx.2.cache before)) := by
    rw [cache_ok, project_marked, frame]
  have compared := initial_record_native_source decode setup.source.crypto key setup.source world stop direction ordinal writer interpret value
    raw.1 (slotMarked (replaceRecord (afterRecordSeal value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
      raw.1 before.1.1.server.world.world) before)) (advance raw)
  rw [changed] at compared
  have erased := congrArg (fun work => (fun result => (some result.1.1, result.1.2)) <$> work) compared
  simpa only [Functor.map_map, Option.map_some] using erased

/-- Actual known material, including byte aliases, restores the complete original seal/hash/writer source in component mode from only its local incoming prefix. -/
theorem initial_sealing_known_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (material : ratchet.RatchetMaterial) (plaintext : Slice U8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before) :
    (fun result => (result.1.1.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse interpret)),
      projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordSealing decode writer {value with material := .known material} plaintext).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((nativeSealing setup codec writer interpret key {value with material := .known material} plaintext).run
            (projectState key ctx.cache before)) := by
  refine sealing_source_of_run setup codec decode world stop direction ordinal writer interpret key
    {value with material := .known material} plaintext before (next, ctx) held
    (fun result => (next + 1, Known.afterSeal ctx next
      (materialSealInput (.known material) (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        (TranscriptAuthParts.absSlice plaintext)) result.1 result.2)) ?_ ?_
  · intro result; rfl
  · exact record_seal_word_known_run decode setup.source.crypto key decode setup.source world stop direction ordinal
      material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
      (TranscriptAuthParts.absSlice plaintext) before next ctx held.2.2.2

/-- The actual selected component branch restores the same complete original source without nonce admission or freshness, including previously used nonces. -/
theorem initial_sealing_hidden_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (nonce : CtxNonce) (plaintext : Slice U8)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before) :
    (fun result => (result.1.1.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse interpret)),
      projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordSealing decode writer {value with material := .hidden nonce} plaintext).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((nativeSealing setup codec writer interpret key {value with material := .hidden nonce} plaintext).run
            (projectState key ctx.cache before)) := by
  refine sealing_source_of_run setup codec decode world stop direction ordinal writer interpret key
    {value with material := .hidden nonce} plaintext before (next, ctx) held
    (fun result => (next, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after ctx
      ⟨nonce, RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value,
        TranscriptAuthParts.absSlice plaintext⟩ result.1 result.2)) ?_ ?_
  · intro result; rfl
  · exact record_seal_word_hidden_run decode setup.source.crypto key setup.source world stop direction ordinal
      nonce (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
      (TranscriptAuthParts.absSlice plaintext) before next ctx


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_hidden_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_hidden_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_known_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_record_native_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_hidden_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_record_native_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_hidden_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_state_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativeSealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_hidden_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_hidden_fresh_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningSource
import BeaconcryptCore.Computational.RegistrationNativeRecordJournal

/-! The actual Beacon opening callback executes the original pure local AEAD presentation, retains its output Slice representability gate and appends its original marker before the call. Its temporary local primitive state is unchanged and discarded; the persistent Word, observation list and shared CTX state are not reset or charged by this callback. The earlier commitment hash and the complete conditional Finish composition remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The entered original opening primitive keeps every local state coordinate and retains the actual output representability gate. -/
theorem primitive_open_run {Auxiliary : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (request : record.AeadRequest) (before : RawCtxSharedPrimitive.SharedState Auxiliary) :
    (RegistrationRecordPrimitives.implementation crypto writer (.openAead request)).run before =
      pure (RegistrationAuthenticationShared.openedBytes
        (RawCtxSourceOpen.baseOpen crypto.crypto (RegistrationRecordPrimitives.openInput request)), before) := by
  rfl

/-- The actual Beacon record AST appends its opening marker before the pure callback, including every optional rejection. -/
theorem record_open_run {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK Auxiliary : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (request : record.AeadRequest)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.record (n := n) setup wire (.openAead request)).run owners).run environment) =
      pure ((RegistrationAuthenticationShared.openedBytes
        (RawCtxSourceOpen.baseOpen setup.source.crypto (RegistrationRecordPrimitives.openInput request)), owners),
          { environment with recordRequests := environment.recordRequests ++ [.openAead] }) := by
  rw [RegistrationNativeRecordJournal.record_eq]
  change (RegistrationNativeBeaconFrontend.sample
    (Prod.fst <$> (RegistrationRecordPrimitives.implementation setup.source wire.frameWrite (.openAead request)).run ((), ∅))
      |>.run owners |>.run { environment with recordRequests := environment.recordRequests ++ [.openAead] }) = _
  rw [primitive_open_run]
  simp only [map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure, StateT.run_pure]

/-- The actual persistent Beacon wrapper preserves every observation and complete Word while retaining the local pre-call marker and exact optional output. -/
theorem beacon_open_run {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (request : record.AeadRequest)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH setup wire (.openAead request)).run
      owners).run environment).run before) =
      pure (((RegistrationAuthenticationShared.openedBytes
        (RawCtxSourceOpen.baseOpen setup.source.crypto (RegistrationRecordPrimitives.openInput request)), owners),
          { environment with recordRequests := environment.recordRequests ++ [.openAead] }), before) := by
  have recorded := record_open_run (n := n) (source := source) setup wire request owners environment
  dsimp only [StateT.run] at recorded
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH, StateT.run,
    recorded]
  rfl

/-- The executable compound callback retains the original optional Slice conversion after exactly one literal payload call. -/
noncomputable def payloadAbiWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) :
    ServiceM n source P KemSK (core.option.Option (Slice U8)) :=
  RegistrationAuthenticationShared.openedBytes <$> payloadWord material prepared payload context

/-- Output conversion retains the same complete Word and CTX run; it makes no query and changes no state. -/
theorem payload_abi_word_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext)
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadAbiWord material prepared payload context).run before))).run (next, ctx) =
      (fun result => ((RegistrationAuthenticationShared.openedBytes result.1.1, result.1.2), result.2)) <$>
        (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
          (simulateQ (evaluateCells kdf world stop direction ordinal)
            ((payloadWord material prepared payload context).run before))).run (next, ctx) := by
  have mapped : (payloadAbiWord material prepared payload context : ServiceM n source P KemSK _).run before =
      (fun result => (RegistrationAuthenticationShared.openedBytes result.1, result.2)) <$>
        (payloadWord material prepared payload context).run before := by
    exact StateT.run_map _ _ _
  rw [mapped]
  simp only [simulateQ_map, StateT.run_map]

/-- The exact native Slice conversion restores the complete original Word and CTX at the same single source hash. -/
theorem payload_abi_word_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before) :
    let input := payloadInput material prepared payload context
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)
    let canonical := AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next material ctx)
    let target := RawCtxCanonicalOpening.selectedTarget native (RawCtxNativeFramePrelude.contextSlices context)
      (payload_parsed payload ad sender context admitted) (payload_width material prepared payload context)
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((payloadAbiWord material prepared payload context).run before))).run (next, ctx) =
      (fun result => ((RegistrationAuthenticationShared.openedBytes result.1, result.2), (Material.nextAfterOpening next input,
        RawCtxSelectedMessageOpening.retain next material ctx
          (RawCtxCanonicalOpening.afterOpening canonical target result.2.1.1.server.world.world.primitive.2)))) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          ((nativePayloadWord crypto native (RawCtxNativeFramePrelude.contextSlices context)).run
            (projectState key ctx.cache before)) := by
  dsimp only
  rw [payload_abi_word_run]
  simpa only [Functor.map_map] using congrArg
    (fun work => (fun result => ((RegistrationAuthenticationShared.openedBytes result.1.1, result.1.2), result.2)) <$> work)
    (payload_word_source key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
      before next ctx held)

/-- Actual converted opening replies preserve the complete supported prefix, with all source facts derived from the original payload call. -/
theorem payload_abi_word_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : (core.option.Option (Slice U8) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadAbiWord material prepared payload context).run before))).run (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  rw [payload_abi_word_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact payload_word_prefix key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
    before next ctx held raw reached

/-- Malformed protected payloads retain the exact native None result without a component query or state change. -/
theorem payload_abi_word_rejected {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (payload : Slice U8)
    (context : record.OpenFrameContext)
    (malformed : RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) = none) :
    (payloadAbiWord material prepared payload context : ServiceM n source P KemSK (core.option.Option (Slice U8))) =
      pure .None := by
  rw [payloadAbiWord, payload_word_rejected material prepared payload context malformed]
  simp only [map_pure, RegistrationAuthenticationShared.openedBytes]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.primitive_open_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.primitive_open_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_open_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_open_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_open_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_open_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAbiWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAbiWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_rejected

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.primitive_open_run includes [
  BeaconcryptCore.Computational.RegistrationRecordPrimitives.implementation,
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.openedBytes]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_open_run includes [
  BeaconcryptCore.Computational.RegistrationNativeRecordJournal.record_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.primitive_open_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_open_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.record_open_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAbiWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadWord,
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.openedBytes]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_rejected includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_word_rejected]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAbiWord excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveH]

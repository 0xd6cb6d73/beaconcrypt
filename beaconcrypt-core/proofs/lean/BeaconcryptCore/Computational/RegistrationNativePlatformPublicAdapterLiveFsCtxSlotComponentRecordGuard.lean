-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordWordSource

/-! The original public frame-size guard observes only actual stored send counters and sender identifiers. Physical role dispatch preserves complete reached Word/CTX state; no chain rendering, extra query or caller admission certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The original public guard shell reads only the actual current send counters and sender metadata, without material/key interpretation. -/
def recordShell (before : RecordState n) : CborRecordWorldClient.Shell :=
  ⟨before.server.map (fun server => ⟨server.sender, fun keyId =>
      (server.records.server.peers keyId).map (fun peer => peer.kernel.control.send_sequence.val)⟩),
    fun owner => (before.owners[owner]?).bind (fun phase => match phase with
      | .inactive _ => none
      | .established shell kernel => some ⟨shell.identityKeyId, kernel.control.send_sequence.val⟩)⟩

/-- Source interpretation preserves the exact public frame-size guard shell for every key, cache, phase, peer alias and actual stored send counter. -/
theorem record_shell_source (key : CtxRomAuth.CtxKey) (cache : CtxRomAuth.CtxRO.QueryCache)
    (before : RecordState n) : recordShell before =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH (projectRecord key cache before) := by
  simp only [recordShell, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH,
    projectRecord, Option.map_map]
  congr 1
  · congr 1
    funext server
    dsimp only [Function.comp_apply, RawCtxGenericRoleStorage.mapServer]
    congr 1
    funext keyId
    rw [Option.map_map]
    rfl
  · funext owner
    rw [List.getElem?_map]
    cases found : before.owners[owner]? with
    | none => rfl
    | some phase => cases phase <;> rfl

/-- Literal physical World record dispatch runs the closed original Server or Beacon operation exactly once. -/
noncomputable def recordWorldQuery
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (ServiceM n source P KemSK)
  | .inl (.inl input) => serverRecordStep reserve route decode (.inl input)
  | .inl (.inr raw) => serverRecordStep reserve route decode (.inr raw)
  | .inr (owner, .inl plain) => beaconRecordStep reserve decode owner (.inl plain)
  | .inr (owner, .inr raw) => beaconRecordStep reserve decode owner (.inr raw)


/-- Each literal physical dispatch branch restores the original complete native reply/Word marginal; all callback/source facts are internal and final CTX is explicitly erased. -/
theorem record_world_query_source
    {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((recordWorldQuery reserve route decode query).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldRecordH
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
          route decode query)).run (projectState key ctx.2.cache before)) := by
  cases query with
  | inl operation =>
    cases operation with
    | inl input => exact server_record_step_source setup codec reserve world stop direction ordinal route decode (.inl input) before ctx held
    | inr raw => exact server_record_step_source setup codec reserve world stop direction ordinal route decode (.inr raw) before ctx held
  | inr input =>
    rcases input with ⟨owner, operation⟩
    cases operation with
    | inl plain => exact beacon_record_step_source setup codec reserve world stop direction ordinal decode owner (.inl plain) before ctx held
    | inr raw => exact beacon_record_step_source setup codec reserve world stop direction ordinal decode owner (.inr raw) before ctx held

/-- Actual physical dispatch preserves full changing Word/CTX Prefix from its SAME concrete role-step support and incoming local Prefix alone. -/
theorem record_world_query_prefix
    (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((recordWorldQuery reserve route decode query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | inl operation =>
    cases operation with
    | inl input => exact server_record_step_prefix crypto key kdf world stop direction ordinal reserve route decode (.inl input) before ctx held result supported
    | inr raw => exact server_record_step_prefix crypto key kdf world stop direction ordinal reserve route decode (.inr raw) before ctx held result supported
  | inr input =>
    rcases input with ⟨owner, operation⟩
    cases operation with
    | inl plain => exact beacon_record_step_prefix crypto key kdf world stop direction ordinal reserve decode owner (.inl plain) before ctx held result supported
    | inr raw => exact beacon_record_step_prefix crypto key kdf world stop direction ordinal reserve decode owner (.inr raw) before ctx held result supported

/-- The literal original public length refusal runs before any physical record callback and returns its ordinary reply unchanged. -/
noncomputable def guardedRecordWord
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) :
    ServiceM n source P KemSK ((PqxdhRecordLiftInterface.RecordSpec .O).Range query) := fun before =>
  match CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (recordShell before.1.1.server.world.world) with
  | some reply => pure (reply, before)
  | none => (recordWorldQuery reserve route decode query).run before

private theorem native_guarded_record_run
    {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.guardedRecordH
      setup codec reserve route query)).run before =
      (match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH before.1.1.server.world.world) with
      | some reply => pure (reply, before)
      | none => (nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordClientH
          setup codec reserve route query)).run before) := by
  rw [native_world_record_work_run]
  change (fun result => (result.1.1, recordNativeWorldCommit before result.1.2 result.2)) <$>
    ((match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH before.1.1.server.world.world) with
    | some reply => pure (reply, before.1.1.server.world.world)
    | none => (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordClientH
        setup codec reserve route query).run before.1.1.server.world.world).run before.1.1.platform) = _
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH before.1.1.server.world.world) with
  | none => rfl
  | some reply => simp only [StateT.run_pure, map_pure]; rfl


private theorem compiled_guarded_record_run
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    (guardedRecordWord reserve route decode query).run before =
      (match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
        (recordShell before.1.1.server.world.world) with
      | some reply => pure (reply, before)
      | none => (recordWorldQuery reserve route decode query).run before) := rfl

/-- The original public size guard preserves the complete native reply/Word source marginal, supplying actual shell equality and every admitted record callback internally. Refusal performs no callback. -/
theorem guarded_record_word_source
    {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((guardedRecordWord reserve route codec.frameRead query).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.guardedRecordH
          setup codec reserve route query)).run (projectState key ctx.2.cache before)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  rw [compiled_guarded_record_run, native_guarded_record_run]
  have shell : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.shellH
      (projectState key ctx.2.cache before).1.1.server.world.world = recordShell before.1.1.server.world.world :=
    (record_shell_source key ctx.2.cache before.1.1.server.world.world).symm
  rw [shell]
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (recordShell before.1.1.server.world.world) with
  | none => exact record_world_query_source setup codec reserve world stop direction ordinal route codec.frameRead query before ctx held
  | some reply => simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-- The actual public size guard preserves full changing Prefix through both literal pure refusal and the SAME supported admitted physical record computation. -/
theorem guarded_record_word_prefix
    (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((guardedRecordWord reserve route decode query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [compiled_guarded_record_run] at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (recordShell before.1.1.server.world.world) with
  | none =>
    simp only [refused] at supported
    exact record_world_query_prefix crypto key kdf world stop direction ordinal reserve route decode query before ctx held result supported
  | some reply =>
    simp only [refused, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordShell
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_shell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_shell_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordWorldQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordWorldQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guardedRecordWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guardedRecordWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordWorldQuery includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecordStep,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecordStep]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guardedRecordWord includes [
  BeaconcryptCore.Computational.CborRecordWorldClient.refusal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordWorldQuery,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordShell]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_shell_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guarded_record_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_world_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordShell excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.guardedRecordWord excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

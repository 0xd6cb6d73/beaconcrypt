-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordNativeStorage

/-! Actual record storage and attempted frames publish over the SAME reached Word, retaining primitive counts/cache, platform, providers, all old receipts and root cache. Both physical roles keep original absent/refusal outcomes; no stale before-state rejoin is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Every actual attempted frame receives its original physical tag, including failed writer attempts. -/
def produceRecord (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames)
    (before : RecordState n) : RecordState n :=
  {before with produced := before.produced ++ frames.map (fun frame => (tag, frame))}

/-- Returned Server storage publishes over the actual reached Word; all other World/platform/history/provider fields are retained. -/
def publishServerRecord (sender : Std.U64)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel)
    (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : State n source P KemSK) :
    State n source P KemSK :=
  replaceRecord (produceRecord tag frames {before.1.1.server.world.world with
    server := some ⟨sender, storage⟩}) before

/-- Returned physical Beacon phase/attempts publish over the actual reached Word with its complete original frame journal. -/
def publishBeaconRecord (owner : Nat) (storage : RecordBeacon)
    (frames : Frames) (before : State n source P KemSK) : State n source P KemSK :=
  replaceRecord (produceRecord (PqxdhDeploymentNative.beaconTag owner) frames
    {before.1.1.server.world.world with
      owners := before.1.1.server.world.world.owners.set owner storage.1
      ownerRaw := Function.update before.1.1.server.world.world.ownerRaw owner storage.2}) before

/-- Pure attempted-frame publication commutes with complete source restoration at the SAME actual cache. -/
theorem project_produce_record (key : CtxRomAuth.CtxKey) (cache : CtxRomAuth.CtxRO.QueryCache)
    (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : RecordState n) :
    projectRecord key cache (produceRecord tag frames before) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH tag frames
        (projectRecord key cache before) := rfl

/-- Complete reached Server publication restores the same stored AD/full peer family and exact original tagged frames, without a source or frame premise. -/
theorem project_publish_server_record (key : CtxRomAuth.CtxKey) (cache : CtxRomAuth.CtxRO.QueryCache)
    (sender : Std.U64)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel)
    (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : State n source P KemSK) :
    projectState key cache (publishServerRecord sender storage tag frames before) =
      replaceSourceRecord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH tag frames
        {(projectState key cache before).1.1.server.world.world with
          server := some ⟨sender, mapRecordServer key storage⟩}) (projectState key cache before) := rfl

/-- Complete reached Beacon publication retains the physical index, exact shell/attempts and every frame under source restoration; BOTH opaque chains are mapped only in the source view. -/
theorem project_publish_beacon_record (key : CtxRomAuth.CtxKey) (cache : CtxRomAuth.CtxRO.QueryCache)
    (owner : Nat) (storage : RecordBeacon) (frames : Frames) (before : State n source P KemSK) :
    projectState key cache (publishBeaconRecord owner storage frames before) =
      replaceSourceRecord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH
        (PqxdhDeploymentNative.beaconTag owner) frames
        {(projectState key cache before).1.1.server.world.world with
          owners := (projectState key cache before).1.1.server.world.world.owners.set owner
            (projectRecordBeacon key storage).1
          ownerRaw := Function.update (projectState key cache before).1.1.server.world.world.ownerRaw owner
            (projectRecordBeacon key storage).2}) (projectState key cache before) := by
  simp only [publishBeaconRecord, produceRecord, projectState, projectWord, projectNative,
    projectEnvironment, projectRecord, replaceRecord, replaceSourceRecord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH, projectRecordBeacon, List.map_set]

/-- Actual Server publication changes no current cut/local counter/marker or old receipt, so incoming local Prefix is retained internally. -/
theorem publish_server_record_prefix (key : CtxRomAuth.CtxKey)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (sender : Std.U64)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel)
    (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : State n source P KemSK)
    (held : PrefixInv key ctx before) : PrefixInv key ctx (publishServerRecord sender storage tag frames before) := held

/-- Actual physical Beacon publication retains the same complete local Prefix and every old own-cut receipt. -/
theorem publish_beacon_record_prefix (key : CtxRomAuth.CtxKey)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (owner : Nat) (storage : RecordBeacon)
    (frames : Frames) (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    PrefixInv key ctx (publishBeaconRecord owner storage frames before) := held

/-- Actual Server record work runs the closed stored-AD controller once and publishes its returned storage/frames over its SAME reached Word. Missing Server outcomes remain original pure data. -/
noncomputable def serverRecordStep
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) : ServiceM n source P KemSK (RawCtxServerMixed.SourceSpec.Range query) :=
  fun before => match before.1.1.server.world.world.server with
  | none => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, before)
  | some server =>
      (fun result => (result.1.1.1, publishServerRecord server.sender result.1.1.2
        (PqxdhDeploymentNative.serverTag query) result.1.2 result.2)) <$>
        (((serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender) route decode query).run
          server.records).run []).run before

/-- Actual physical Beacon work keeps the original missing-owner result and publishes full returned phase/attempts and all frames over the SAME reached Word. -/
noncomputable def beaconRecordStep
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    ServiceM n source P KemSK (RawCtxMixedOwner.SourceSpec.Range query) := fun before =>
  match before.1.1.server.world.world.owners[owner]? with
  | none => pure (PqxdhDeploymentNative.absent query, before)
  | some phase =>
      (fun result => (result.1.1.1, publishBeaconRecord owner result.1.1.2 result.1.2 result.2)) <$>
        (((beaconRecords reserve decode query).run (phase, before.1.1.server.world.world.ownerRaw owner)).run []).run before


private theorem server_record_step_run
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) :
    (serverRecordStep reserve route decode query).run before =
      (match before.1.1.server.world.world.server with
      | none => match query with
          | .inl _ => pure (none, before)
          | .inr _ => pure (.None, before)
      | some server =>
          (fun result => (result.1.1.1, publishServerRecord server.sender result.1.1.2
            (PqxdhDeploymentNative.serverTag query) result.1.2 result.2)) <$>
            (((serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender) route decode query).run
              server.records).run []).run before) := rfl

private theorem beacon_record_step_run
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) :
    (beaconRecordStep reserve decode owner query).run before =
      (match before.1.1.server.world.world.owners[owner]? with
      | none => pure (PqxdhDeploymentNative.absent query, before)
      | some phase =>
          (fun result => (result.1.1.1, publishBeaconRecord owner result.1.1.2 result.1.2 result.2)) <$>
            (((beaconRecords reserve decode query).run
              (phase, before.1.1.server.world.world.ownerRaw owner)).run []).run before) := rfl

/-- Every supported actual Server step derives full reached Word/CTX Prefix from its SAME closed storage operation and publishes only over that actual reached state. -/
theorem server_record_step_prefix
    (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (RawCtxServerMixed.SourceSpec.Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((serverRecordStep reserve route decode query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [server_record_step_run] at supported
  cases found : before.1.1.server.world.world.server with
  | none =>
    cases query <;>
      simp only [found, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    all_goals subst result
    all_goals exact held
  | some server =>
    simp only [found, simulateQ_map, StateT.run_map, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    exact publish_server_record_prefix key actual.2 server.sender actual.1.1.1.2
      (PqxdhDeploymentNative.serverTag query) actual.1.1.2 actual.1.2
      (server_query_prefix crypto key kdf world stop direction ordinal reserve PqxdhRefinement.absBytes
        (fun _ => server.sender) route decode query server.records [] before ctx held actual reached)

/-- Every supported actual physical Beacon step derives full changing Prefix internally, including absent/inactive owners and all failed receive/send/writer outcomes. -/
theorem beacon_record_step_prefix
    (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((beaconRecordStep reserve decode owner query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [beacon_record_step_run] at supported
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none =>
    simp only [found, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | some phase =>
    simp only [found, simulateQ_map, StateT.run_map, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    exact publish_beacon_record_prefix key actual.2 owner actual.1.1.1.2 actual.1.1.2 actual.1.2
      (beacon_query_prefix crypto key kdf world stop direction ordinal reserve decode query
        (phase, before.1.1.server.world.world.ownerRaw owner) [] before ctx held actual reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.produceRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.produceRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishServerRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishServerRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishBeaconRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishBeaconRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.project_produce_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.project_produce_record
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.project_publish_server_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.project_publish_server_record
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.project_publish_beacon_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.project_publish_beacon_record
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publish_server_record_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publish_server_record_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publish_beacon_record_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publish_beacon_record_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecordStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecordStep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecordStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecordStep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishServerRecord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.produceRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishBeaconRecord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.produceRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecordStep includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecords,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishServerRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecordStep includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecords,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.publishBeaconRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.serverRecordStep excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecordStep excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

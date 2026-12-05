-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordPublication

/-! Complete physical record-step source transport keeps the same original World/platform computation and every reached native/history/provider/root field. Primitive/frame carrier transport and pure storage publication are combined before any marginal is taken. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- The actual returned complete native World and platform publish together while every provider/history/root and remaining native coordinate is retained. -/
def recordNativeWorldCommit
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) (platform : P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let reached := replaceSourceRecord world before
  (({reached.1.1 with platform}, before.1.2), before.2)

/-- Exact original World/platform work embeds with its full actual result and both reached states, without a caller body or source law. -/
noncomputable def nativeWorldRecordWork
    (work : StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n)
      (StateT P (OracleComp (CellService.Spec + unifSpec))) A) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A :=
  fun before => (fun result => (result.1.1, recordNativeWorldCommit before result.1.2 result.2)) <$>
    (work.run before.1.1.server.world.world).run before.1.1.platform

/-- Full original World/platform run equation retains both actual reached states and the unchanged base Cell/coin computation. -/
theorem native_world_record_work_run
    (work : StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n)
      (StateT P (OracleComp (CellService.Spec + unifSpec))) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeWorldRecordWork work).run before =
      (fun result => (result.1.1, recordNativeWorldCommit before result.1.2 result.2)) <$>
        (work.run before.1.1.server.world.world).run before.1.1.platform := rfl

private theorem native_server_step_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (world : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) (platform : P) :
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverStepH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
      route decode query).run world).run platform =
      (match world.server with
      | none => match query with
          | .inl _ => pure ((none, world), platform)
          | .inr _ => pure ((.None, world), platform)
      | some server =>
          (fun result => ((result.1.1.1, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH
            (PqxdhDeploymentNative.serverTag query) result.2.2
            {world with server := some {server with records := result.1.1.2}, primitive := result.1.2}), result.2.1)) <$>
            (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRecordH
              RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
              PqxdhRefinement.absBytes (fun _ => server.sender) route decode query).run server.records).run world.primitive).run
                (platform, [])) := rfl

/-- The complete original physical Server step is the same literal stored-AD operation and same-reached full Word/frame publication, across every missing-Server and actual callback result. -/
theorem native_server_record_step_publication
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverStepH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
      route decode query)).run before =
      (match before.1.1.server.world.world.server with
      | none => match query with
          | .inl _ => pure (none, before)
          | .inr _ => pure (.None, before)
      | some server =>
          (fun result => (result.1.1.1, replaceSourceRecord
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH
              (PqxdhDeploymentNative.serverTag query) result.1.2
              {result.2.1.1.server.world.world with server := some {server with records := result.1.1.2}}) result.2)) <$>
            (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
              (RawCtxChainOwner.ownerImpl (nativeOwnerCalls setup codec reserve)) PqxdhRefinement.absBytes
              (fun _ => server.sender) route decode query).run server.records).run []).run before) := by
  rw [native_world_record_work_run, native_server_step_run]
  cases found : before.1.1.server.world.world.server with
  | none => cases query <;> simp only [map_pure] <;> rfl
  | some server =>
    dsimp only
    rw [native_server_records_record_work, native_record_work_run]
    simp only [Functor.map_map]
    rfl


private theorem native_beacon_step_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (world : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) (platform : P) :
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconStepH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
      decode owner query).run world).run platform =
      (match world.owners[owner]? with
      | none => pure ((PqxdhDeploymentNative.absent query, world), platform)
      | some phase =>
          (fun result => ((result.1.1.1, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH
            (PqxdhDeploymentNative.beaconTag owner) result.2.2
            {world with
              owners := world.owners.set owner result.1.1.2.1,
              ownerRaw := Function.update world.ownerRaw owner result.1.1.2.2,
              primitive := result.1.2}), result.2.1)) <$>
            (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordH
              RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
              decode query).run (phase, world.ownerRaw owner)).run world.primitive).run (platform, [])) := rfl

/-- The complete original physical Beacon step uses the SAME phase-shell operation, actual returned attempts/kernel/frames and full reached Word/platform state, including missing physical owners. -/
theorem native_beacon_record_step_publication
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconStepH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
      decode owner query)).run before =
      (match before.1.1.server.world.world.owners[owner]? with
      | none => pure (PqxdhDeploymentNative.absent query, before)
      | some phase =>
          (fun result => (result.1.1.1, replaceSourceRecord
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH
              (PqxdhDeploymentNative.beaconTag owner) result.1.2
              {result.2.1.1.server.world.world with
                owners := result.2.1.1.server.world.world.owners.set owner result.1.1.2.1,
                ownerRaw := Function.update result.2.1.1.server.world.world.ownerRaw owner result.1.1.2.2}) result.2)) <$>
            (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
              (RawCtxChainOwner.ownerImpl (nativeOwnerCalls setup codec reserve)) decode query).run
              (phase, before.1.1.server.world.world.ownerRaw owner)).run []).run before) := by
  rw [native_world_record_work_run, native_beacon_step_run]
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none => simp only [map_pure]; rfl
  | some phase =>
    dsimp only
    rw [native_beacon_records_record_work, native_record_work_run]
    simp only [Functor.map_map]
    rfl

private theorem compiled_server_step_run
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

private theorem compiled_beacon_step_run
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


/-- Actual compiled physical Server work restores the complete original native reply/Word as ONE marginal. All actual storage/callback/poststate laws are internal; changing CTX Prefix remains separately preserved. -/
theorem server_record_step_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((serverRecordStep reserve route decode query).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverStepH
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
          route decode query)).run (projectState key ctx.2.cache before)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  rw [compiled_server_step_run, native_server_record_step_publication]
  have projected : (projectState key ctx.2.cache before).1.1.server.world.world.server =
      before.1.1.server.world.world.server.map (fun server =>
        ⟨server.sender, mapRecordServer key server.records⟩) := rfl
  rw [projected]
  cases found : before.1.1.server.world.world.server with
  | none => cases query <;> simp only [Option.map_none, simulateQ_pure, StateT.run_pure, map_pure]
  | some server =>
    dsimp only
    simp only [Option.map_some, simulateQ_map, StateT.run_map, Functor.map_map]
    have law := server_query_source setup codec reserve world stop direction ordinal PqxdhRefinement.absBytes
      (fun _ => server.sender) route decode query server.records [] before ctx held
    dsimp only at law
    have wrapped := congrArg (fun work => (fun result => (result.1.1.1, replaceSourceRecord
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH
        (PqxdhDeploymentNative.serverTag query) result.1.2
        {result.2.1.1.server.world.world with server := some ⟨server.sender, result.1.1.2⟩}) result.2)) <$> work) law
    simpa only [Functor.map_map, project_publish_server_record] using wrapped


/-- Actual compiled physical Beacon work restores the complete original native reply/Word as ONE marginal, retaining physical phase/attempt publication and every reached effect. Changing CTX Prefix is separately preserved. -/
theorem beacon_record_step_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((beaconRecordStep reserve decode owner query).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((nativeWorldRecordWork (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconStepH
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
          decode owner query)).run (projectState key ctx.2.cache before)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  rw [compiled_beacon_step_run, native_beacon_record_step_publication]
  have projected : (projectState key ctx.2.cache before).1.1.server.world.world.owners[owner]? =
      before.1.1.server.world.world.owners[owner]?.map (projectPhase key) := by
    change (before.1.1.server.world.world.owners.map (projectPhase key))[owner]? = _
    rw [List.getElem?_map]
  rw [projected]
  cases found : before.1.1.server.world.world.owners[owner]? with
  | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, map_pure]
  | some phase =>
    dsimp only
    simp only [Option.map_some, simulateQ_map, StateT.run_map, Functor.map_map]
    have law := beacon_query_source setup codec reserve world stop direction ordinal decode query
      (phase, before.1.1.server.world.world.ownerRaw owner) [] before ctx held
    dsimp only at law
    have wrapped := congrArg (fun work => (fun result => (result.1.1.1, replaceSourceRecord
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH
        (PqxdhDeploymentNative.beaconTag owner) result.1.2
        {result.2.1.1.server.world.world with
          owners := result.2.1.1.server.world.world.owners.set owner result.1.1.2.1
          ownerRaw := Function.update result.2.1.1.server.world.world.ownerRaw owner result.1.1.2.2}) result.2)) <$> work) law
    simp only [Functor.map_map, project_publish_beacon_record] at wrapped ⊢
    convert wrapped using 1
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeWorldCommit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeWorldCommit
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeWorldRecordWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeWorldRecordWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_world_record_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_world_record_work_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_record_step_publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_record_step_publication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_record_step_publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_record_step_publication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeWorldCommit includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceSourceRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeWorldRecordWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordNativeWorldCommit]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_record_step_publication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_records_record_work]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_record_step_publication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_records_record_work]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_record_step_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.server_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_server_record_step_publication]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_record_step_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_beacon_record_step_publication]

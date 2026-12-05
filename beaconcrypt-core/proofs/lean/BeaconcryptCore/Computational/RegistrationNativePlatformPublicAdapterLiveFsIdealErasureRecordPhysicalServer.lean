-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordServer
/-! Physical Server record publication installs the SAME returned storage and ALL attempted frames over the actual reached local state. The original owner-view classifier is derived from the unchanged physical owner table; no caller stability or source certificate is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Physical Server publication preserves the other viewed Native coordinates, Word/cache/history and provider state, while publishing the exact returned record storage and tagged attempted frames. -/
def publishViewedServerRecord (sender : Std.U64)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel)
    (tag : PqxdhDeploymentInterface.FrameTag)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let server := before.1.1.1
  let record := Records.produceRecord tag frames {server.world.world with server := some ⟨sender, storage⟩}
  ((({server with world := {server.world with world := record}}, before.1.1.2), before.1.2), before.2)

/-- The actual physical Server publication commutes with the full local view unconditionally; the physical owner table used by the owner-view classifier is unchanged. -/
theorem slotView_publishServerRecord (direction : Direction) (position : Nat) (sender : Std.U64)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel)
    (tag : PqxdhDeploymentInterface.FrameTag)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) :
    slotView direction position (Records.publishServerRecord sender storage tag frames before) =
      publishViewedServerRecord (source := source) sender storage tag frames (slotView direction position before) := by
  rfl

/-- The actual physical Server entry chooses its own entering optional server and publishes only the returned records/frames over the SAME reached state. -/
theorem record_physical_server_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) :
    (Records.serverRecordStep reserve route frameDecode query).run before =
      (match before.1.1.server.world.world.server with
      | none => match query with
        | .inl _ => pure (none, before)
        | .inr _ => pure (.None, before)
      | some server =>
        (fun result => (result.1.1.1, Records.publishServerRecord server.sender result.1.1.2
          (PqxdhDeploymentNative.serverTag query) result.1.2 result.2)) <$>
          (((Records.serverRecords reserve PqxdhRefinement.absBytes (fun _ => server.sender) route frameDecode query).run
            server.records).run []).run before) := by
  rfl

/-- This intermediate physical Server return index is computed from the actual optional server and its actual peer lookup and finite receive preparation. -/
noncomputable def recordPhysicalServerArgumentsAt
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : SlotViewType n source P KemSK)
    (selected : Option (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server Kernel)) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match selected with
  | none => none
  | some server => recordServerArgumentsAt (source := source) kdf world direction position PqxdhRefinement.absBytes
      frameDecode query server.records before (recordServerPeer route query server.records)


/-- The selected physical Server step publishes the actual returned storage and attempted frames over the SAME reached viewed state. Missing physical servers return the original None with unchanged local state. -/
noncomputable def erasedRecordPhysicalServerAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : SlotViewType n source P KemSK)
    (selected : Option (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server Kernel)) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordOwnerReplyAt Kept
        (recordPhysicalServerArgumentsAt (source := source) kdf world direction position route frameDecode query before selected)
        (recordServerOwnerQuery query) × SlotViewType n source P KemSK) :=
  match selected with
  | none => match query with
    | .inl _ => pure (none, before)
    | .inr _ => pure (none, before)
  | some server =>
    (fun result => (result.1.1.1,
      publishViewedServerRecord (source := source) server.sender result.1.1.2
        (PqxdhDeploymentNative.serverTag query) result.1.2 result.2)) <$>
      erasedRecordServerQuery (source := source) keep kdf world stop direction position reserve
        PqxdhRefinement.absBytes (fun _ => server.sender) route frameDecode query server.records [] before

/-- The physical Server step selects the actual optional server from its entering viewed state; the caller supplies no selected server or return classification. -/
noncomputable def erasedRecordPhysicalServer {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordOwnerReplyAt Kept
        (recordPhysicalServerArgumentsAt (source := source) kdf world direction position route frameDecode query before
          before.1.1.1.world.world.server)
        (recordServerOwnerQuery query) × SlotViewType n source P KemSK) :=
  erasedRecordPhysicalServerAt (source := source) keep kdf world stop direction position reserve route frameDecode query before
    before.1.1.1.world.world.server

/-- The complete actual physical Server step jointly transports its input-dependent reply and full reached local state after publishing the returned storage and all attempted frames, with the original counters and replay. -/
theorem record_physical_server_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordPhysicalServerArgumentsAt (source := source) kdf world direction position route frameDecode query
      (slotView direction position before) (slotView direction position before).1.1.1.world.world.server
    Prod.map
      (Prod.map (recordServerReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.serverRecordStep reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordPhysicalServer (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  dsimp only [erasedRecordPhysicalServer]
  generalize selectedEq : (slotView direction position before).1.1.1.world.world.server = selected
  have actualSelected : before.1.1.server.world.world.server = selected := selectedEq
  clear selectedEq
  rw [record_physical_server_step (source := source)]
  cases selected with
  | none =>
    cases query with
    | inl input =>
      rcases input with ⟨plaintext, keyId⟩
      simp [actualSelected, recordPhysicalServerArgumentsAt,
        erasedRecordPhysicalServerAt, recordServerReplyViewAt, recordServerOwnerQuery, RecordOwnerReplyAt, Prod.map]
    | inr raw =>
      simp [actualSelected, recordPhysicalServerArgumentsAt,
        erasedRecordPhysicalServerAt, recordServerReplyViewAt, recordServerOwnerQuery, RecordOwnerReplyAt,
        recordOpenReplyViewAt, Prod.map]
  | some server =>
    have mapped := congrArg
      (Functor.map (fun result => ((result.1.1.1.1,
        publishViewedServerRecord (source := source) server.sender result.1.1.1.2
          (PqxdhDeploymentNative.serverTag query) result.1.1.2 result.1.2), result.2)))
      (record_server_compiled keep direction position fits decode crypto kdf world stop reserve
        PqxdhRefinement.absBytes (fun _ => server.sender) route frameDecode query server.records [] before next replay)
    simpa [actualSelected, recordPhysicalServerArgumentsAt,
      erasedRecordPhysicalServerAt, StateT.run_map, simulateQ_map, Functor.map_map, Function.comp_def, Prod.map,
      slotView_publishServerRecord] using mapped

/-- The complete actual physical Server step jointly transports its input-dependent reply and full reached local state after publishing the returned storage and all attempted frames, with the original counters and replay and the same approved stamp. -/
theorem record_physical_server_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordPhysicalServerArgumentsAt (source := source) kdf world direction position route frameDecode query
      (slotView direction position before) (slotView direction position before).1.1.1.world.world.server
    Prod.map
      (Prod.map (recordServerReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.serverRecordStep reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordPhysicalServer (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only [erasedRecordPhysicalServer]
  generalize selectedEq : (slotView direction position before).1.1.1.world.world.server = selected
  have actualSelected : before.1.1.server.world.world.server = selected := selectedEq
  clear selectedEq
  rw [record_physical_server_step (source := source)]
  cases selected with
  | none =>
    cases query with
    | inl input =>
      rcases input with ⟨plaintext, keyId⟩
      simp [actualSelected, recordPhysicalServerArgumentsAt,
        erasedRecordPhysicalServerAt, recordServerReplyViewAt, recordServerOwnerQuery, RecordOwnerReplyAt, Prod.map]
    | inr raw =>
      simp [actualSelected, recordPhysicalServerArgumentsAt,
        erasedRecordPhysicalServerAt, recordServerReplyViewAt, recordServerOwnerQuery, RecordOwnerReplyAt,
        recordOpenReplyViewAt, Prod.map]
  | some server =>
    have mapped := congrArg
      (Functor.map (fun result => ((result.1.1.1.1,
        publishViewedServerRecord (source := source) server.sender result.1.1.1.2
          (PqxdhDeploymentNative.serverTag query) result.1.1.2 result.1.2), result.2)))
      (record_server_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve
        PqxdhRefinement.absBytes (fun _ => server.sender) route frameDecode query server.records [] before next replay)
    simpa [actualSelected, recordPhysicalServerArgumentsAt,
      erasedRecordPhysicalServerAt, StateT.run_map, simulateQ_map, Functor.map_map, Function.comp_def, Prod.map,
      slotView_publishServerRecord] using mapped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedServerRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedServerRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishServerRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishServerRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalServerArgumentsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalServerArgumentsAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServerAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServerAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalServerArgumentsAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerArgumentsAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordServerPeer]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServerAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedServerRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordServerQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServer includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalServerAt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishServerRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishServerRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_server_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordSupportedPublish
/-! The original physical Beacon step uses its actual owner-table lookup, returns the SAME compiled reply and publishes actual storage/ALLFrames over the SAME reached state. Local class and selection conditions are discharged internally; final endpoints keep only Fits/ClassDependent. -/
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
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}

/-- Exact original physical Beacon admission and publication, with the original absent reply and empty entering Frames. -/
theorem record_physical_beacon_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) :
    (Records.beaconRecordStep reserve frameDecode owner query).run before =
      (match before.1.1.server.world.world.owners[owner]? with
      | none => pure (PqxdhDeploymentNative.absent query, before)
      | some phase =>
        (fun result => (result.1.1.1, Records.publishBeaconRecord owner result.1.1.2 result.1.2 result.2)) <$>
          (((Records.beaconRecords reserve frameDecode query).run
            (phase, before.1.1.server.world.world.ownerRaw owner)).run []).run before) := by
  rfl

/-- Actual physical admission computes the dynamic reply arguments from the entering table and attempt coordinate. -/
noncomputable def recordPhysicalBeaconArgumentsAt
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (frameDecode : RawCtxReceive.FrameDecoder)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : SlotViewType n source P KemSK)
    (selected : Option (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match selected with
  | none => none
  | some phase => recordBeaconArguments (source := source) kdf world direction position frameDecode query
      (phase, before.1.1.1.world.world.ownerRaw owner) before

/-- The actual selected physical Beacon is compiled with its SAME returned storage, ALLFrames and reached state; missing admission is literal absence. -/
noncomputable def erasedRecordPhysicalBeaconAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : SlotViewType n source P KemSK)
    (selected : Option (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordOwnerReplyAt Kept
        (recordPhysicalBeaconArgumentsAt (source := source) kdf world direction position frameDecode owner query before selected)
        query × SlotViewType n source P KemSK) :=
  match selected with
  | none => match query with
    | .inl _ => pure (none, before)
    | .inr _ => pure (none, before)
  | some phase =>
    (fun result => (result.1.1.1,
      publishViewedBeaconRecord (source := source) owner result.1.1.2 result.1.2 result.2)) <$>
      erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode query
        (phase, before.1.1.1.world.world.ownerRaw owner) [] before

/-- Physical selection is always computed from the actual entering owner table. -/
noncomputable def erasedRecordPhysicalBeacon {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordOwnerReplyAt Kept
        (recordPhysicalBeaconArgumentsAt (source := source) kdf world direction position frameDecode owner query before
          (recordPhysicalOwners (source := source) before)[owner]?) query × SlotViewType n source P KemSK) :=
  erasedRecordPhysicalBeaconAt (source := source) keep kdf world stop direction position reserve frameDecode owner query before
    (recordPhysicalOwners (source := source) before)[owner]?

/-- The complete original physical Beacon ordinary compiler discharges actual admission and all publication conditions internally. -/
theorem record_physical_beacon_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordPhysicalBeaconArgumentsAt (source := source) kdf world direction position frameDecode owner query
      (slotView direction position before) before.1.1.server.world.world.owners[owner]?
    Prod.map
      (Prod.map (recordOwnerReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.beaconRecordStep reserve frameDecode owner query).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordPhysicalBeacon (source := source) keep kdf world stop direction position reserve frameDecode owner query
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  dsimp only
  change _ = (simulateQ (erasedKnownReduction keep decode crypto)
    (erasedRecordPhysicalBeaconAt (source := source) keep kdf world stop direction position reserve frameDecode owner query
      (slotView direction position before) before.1.1.server.world.world.owners[owner]?)).run (next, replay.1, receiveView keep replay.2)
  rw [record_physical_beacon_step]
  cases selected : before.1.1.server.world.world.owners[owner]? with
  | none =>
    cases query <;>
      simp only [recordPhysicalBeaconArgumentsAt, erasedRecordPhysicalBeaconAt, simulateQ_pure,
        StateT.run_pure, LawfulMonad.map_pure', recordOwnerReplyViewAt, PqxdhDeploymentNative.absent,
        Prod.map, id_eq, recordOpenReplyViewAt]
  | some phase =>
    simp only [recordPhysicalBeaconArgumentsAt, erasedRecordPhysicalBeaconAt,
      simulateQ_map, StateT.run_map, Functor.map_map]
    have joined := congrArg (fun work =>
      (fun result => ((result.1.1.1.1,
        publishViewedBeaconRecord (source := source) owner result.1.1.1.2 result.1.1.2 result.1.2), result.2)) <$> work)
      (record_beacon_compiled keep direction position fits decode crypto kdf world stop reserve frameDecode query
        (phase, before.1.1.server.world.world.ownerRaw owner) [] before next replay)
    simp only [Functor.map_map] at joined
    refine Eq.trans ?_ joined
    apply record_map_congr_at_support
    intro actual observed
    exact congrArg (fun viewed =>
      ((recordOwnerReplyViewAt keep (recordBeaconArguments (source := source) kdf world direction position frameDecode query
        (phase, before.1.1.server.world.world.ownerRaw owner) (slotView direction position before)) query actual.1.1.1.1,
        viewed), (Prod.map id (Prod.map id (receiveView keep))) actual.2))
      (record_beacon_supported_compiled_publication keep direction position fits decode crypto kdf world stop
        reserve frameDecode query owner phase (before.1.1.server.world.world.ownerRaw owner) [] before next replay selected actual observed)

/-- The complete original physical Beacon stamped compiler discharges actual admission and all publication conditions internally. -/
theorem record_physical_beacon_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordPhysicalBeaconArgumentsAt (source := source) kdf world direction position frameDecode owner query
      (slotView direction position before) before.1.1.server.world.world.owners[owner]?
    Prod.map
      (Prod.map (recordOwnerReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.beaconRecordStep reserve frameDecode owner query).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordPhysicalBeacon (source := source) keep kdf world stop direction position reserve frameDecode owner query
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only
  change _ = (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
    (erasedRecordPhysicalBeaconAt (source := source) keep kdf world stop direction position reserve frameDecode owner query
      (slotView direction position before) before.1.1.server.world.world.owners[owner]?)).run (next, replay.1, replay.2.1, receiveView keep replay.2.2)
  rw [record_physical_beacon_step]
  cases selected : before.1.1.server.world.world.owners[owner]? with
  | none =>
    cases query <;>
      simp only [recordPhysicalBeaconArgumentsAt, erasedRecordPhysicalBeaconAt, simulateQ_pure,
        StateT.run_pure, LawfulMonad.map_pure', recordOwnerReplyViewAt, PqxdhDeploymentNative.absent,
        Prod.map, id_eq, recordOpenReplyViewAt]
  | some phase =>
    simp only [recordPhysicalBeaconArgumentsAt, erasedRecordPhysicalBeaconAt,
      simulateQ_map, StateT.run_map, Functor.map_map]
    have joined := congrArg (fun work =>
      (fun result => ((result.1.1.1.1,
        publishViewedBeaconRecord (source := source) owner result.1.1.1.2 result.1.1.2 result.1.2), result.2)) <$> work)
      (record_beacon_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve frameDecode query
        (phase, before.1.1.server.world.world.ownerRaw owner) [] before next replay)
    simp only [Functor.map_map] at joined
    refine Eq.trans ?_ joined
    apply record_map_congr_at_support
    intro actual observed
    exact congrArg (fun viewed =>
      ((recordOwnerReplyViewAt keep (recordBeaconArguments (source := source) kdf world direction position frameDecode query
        (phase, before.1.1.server.world.world.ownerRaw owner) (slotView direction position before)) query actual.1.1.1.1,
        viewed), (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) actual.2))
      (record_beacon_supported_compiled_publication_stamped keep stamp respects direction position fits decode crypto kdf world stop
        reserve frameDecode query owner phase (before.1.1.server.world.world.ownerRaw owner) [] before next replay selected actual observed)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalBeaconArgumentsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalBeaconArgumentsAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeaconAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeaconAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalBeaconArgumentsAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconArguments]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeaconAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordBeaconQuery,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedBeaconRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeacon includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPhysicalBeaconAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhysicalOwners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_map_congr_at_support,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_map_congr_at_support,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_compiled_publication_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

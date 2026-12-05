-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordOwnerBase
/-! Actual whole-owner and Beacon compilers retain physical-table provenance and exact initial receive class jointly with the SAME complete result and replay. Every local tag equation is discharged internally from the original computation. -/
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

/-- Actual whole-owner table provenance and exact returned kernel class stay joint through the SAME compiler and replay; both local facts are internally derived. -/
theorem record_owner_joint_compiler_initial_tag {Kept R : Type} (keep : Pqxdh.Bytes → Kept)
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    (fun result => ((recordPhysicalOwners (source := source) result.1.2,
      initialReceiveLineage result.1.1.1.2.kernel), result)) <$>
      (simulateQ reduction (erasedRecordOwnerQuery keep kdf world stop direction position reserve
        sender decode query owner frames before)).run replay =
    (fun result => ((recordPhysicalOwners (source := source) before, initialReceiveLineage owner.kernel), result)) <$>
      (simulateQ reduction (erasedRecordOwnerQuery keep kdf world stop direction position reserve
        sender decode query owner frames before)).run replay := by
  have joint := record_joint_tags
    (erasedRecordOwnerQuery keep kdf world stop direction position reserve sender decode query owner frames before)
    (fun actual => recordPhysicalOwners (source := source) actual.2)
    (fun actual => initialReceiveLineage actual.1.1.2.kernel)
    (recordPhysicalOwners (source := source) before) (initialReceiveLineage owner.kernel)
    (record_owner_physical_owners_tag keep kdf world stop direction position reserve sender decode query owner frames before)
    (record_erased_owner_initial_tag keep kdf world stop direction position reserve sender decode query owner frames before)
  exact record_compiler_tag reduction
    (erasedRecordOwnerQuery keep kdf world stop direction position reserve sender decode query owner frames before)
    (fun actual => (recordPhysicalOwners (source := source) actual.2, initialReceiveLineage actual.1.1.2.kernel))
    (recordPhysicalOwners (source := source) before, initialReceiveLineage owner.kernel) replay joint

/-- Actual Beacon table provenance and exact returned phase class remain joint with the SAME complete result through any original compiler and replay. -/
theorem record_beacon_joint_compiler_initial_tag {Kept R : Type} (keep : Pqxdh.Bytes → Kept)
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    (fun result => ((recordPhysicalOwners (source := source) result.1.2,
      recordBeaconInitialClass result.1.1.1.2), result)) <$>
      (simulateQ reduction (erasedRecordBeaconQuery keep kdf world stop direction position reserve
        decode query beacon frames before)).run replay =
    (fun result => ((recordPhysicalOwners (source := source) before, recordBeaconInitialClass beacon), result)) <$>
      (simulateQ reduction (erasedRecordBeaconQuery keep kdf world stop direction position reserve
        decode query beacon frames before)).run replay := by
  exact record_compiler_tag reduction
    (erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before)
    (fun actual => (recordPhysicalOwners (source := source) actual.2, recordBeaconInitialClass actual.1.1.2))
    (recordPhysicalOwners (source := source) before, recordBeaconInitialClass beacon) replay
    (record_beacon_joint_physical_owners_initial_tag keep kdf world stop direction position reserve decode query beacon frames before)

/-- The actual complete original owner compiler internally retains joint physical-table and exact chain-class provenance with the SAME full result and replay. -/
theorem record_owner_handler_compiled_joint_physical_owners_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordOwnerArguments (source := source) kdf world direction position frameDecode query owner (slotView direction position before)
    (fun result => ((recordPhysicalOwners (source := source) result.1.2, initialReceiveLineage result.1.1.1.2.kernel), result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.ownerHandler reserve sender frameDecode query).run owner).run frames).run before))).run (next, replay)
      ) =
    (fun result => ((recordPhysicalOwners (source := source) (slotView direction position before), initialReceiveLineage owner.kernel), result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode query owner frames
          (slotView direction position before))).run (next, replay.1, receiveView keep replay.2)
      ) := by
  dsimp only
  rw [record_owner_handler_compiled keep direction position fits decode crypto kdf world stop reserve sender frameDecode query owner frames before next replay]
  exact record_owner_joint_compiler_initial_tag keep (erasedKnownReduction keep decode crypto) kdf world stop direction position reserve
    sender frameDecode query owner frames (slotView direction position before) (next, replay.1, receiveView keep replay.2)

/-- The actual complete original owner compiler internally retains joint physical-table and exact chain-class provenance with the SAME full result and replay. -/
theorem record_owner_handler_compiled_stamped_joint_physical_owners_initial_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordOwnerArguments (source := source) kdf world direction position frameDecode query owner (slotView direction position before)
    (fun result => ((recordPhysicalOwners (source := source) result.1.2, initialReceiveLineage result.1.1.1.2.kernel), result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.ownerHandler reserve sender frameDecode query).run owner).run frames).run before))).run (next, replay)
      ) =
    (fun result => ((recordPhysicalOwners (source := source) (slotView direction position before), initialReceiveLineage owner.kernel), result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (erasedRecordOwnerQuery (source := source) keep kdf world stop direction position reserve sender frameDecode query owner frames
          (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  dsimp only
  rw [record_owner_handler_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve sender frameDecode query owner frames before next replay]
  exact record_owner_joint_compiler_initial_tag keep (erasedStampedKnownReduction keep stamp decode crypto) kdf world stop direction position reserve
    sender frameDecode query owner frames (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- The actual complete original beacon compiler internally retains joint physical-table and exact chain-class provenance with the SAME full result and replay. -/
theorem record_beacon_compiled_joint_physical_owners_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordBeaconArguments (source := source) kdf world direction position frameDecode query beacon (slotView direction position before)
    (fun result => ((recordPhysicalOwners (source := source) result.1.2, recordBeaconInitialClass result.1.1.1.2), result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.beaconRecords reserve frameDecode query).run beacon).run frames).run before))).run (next, replay)
      ) =
    (fun result => ((recordPhysicalOwners (source := source) (slotView direction position before), recordBeaconInitialClass beacon), result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode query beacon frames
          (slotView direction position before))).run (next, replay.1, receiveView keep replay.2)
      ) := by
  dsimp only
  rw [record_beacon_compiled keep direction position fits decode crypto kdf world stop reserve frameDecode query beacon frames before next replay]
  exact record_beacon_joint_compiler_initial_tag keep (erasedKnownReduction keep decode crypto) kdf world stop direction position reserve
    frameDecode query beacon frames (slotView direction position before) (next, replay.1, receiveView keep replay.2)

/-- The actual complete original beacon compiler internally retains joint physical-table and exact chain-class provenance with the SAME full result and replay. -/
theorem record_beacon_compiled_stamped_joint_physical_owners_initial_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordBeaconArguments (source := source) kdf world direction position frameDecode query beacon (slotView direction position before)
    (fun result => ((recordPhysicalOwners (source := source) result.1.2, recordBeaconInitialClass result.1.1.1.2), result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.beaconRecords reserve frameDecode query).run beacon).run frames).run before))).run (next, replay)
      ) =
    (fun result => ((recordPhysicalOwners (source := source) (slotView direction position before), recordBeaconInitialClass beacon), result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode query beacon frames
          (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  dsimp only
  rw [record_beacon_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve frameDecode query beacon frames before next replay]
  exact record_beacon_joint_compiler_initial_tag keep (erasedStampedKnownReduction keep stamp decode crypto) kdf world stop direction position reserve
    frameDecode query beacon frames (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_joint_compiler_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_joint_compiler_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_compiler_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_compiler_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_joint_physical_owners_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_joint_physical_owners_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped_joint_physical_owners_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped_joint_physical_owners_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_joint_physical_owners_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_joint_physical_owners_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped_joint_physical_owners_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped_joint_physical_owners_initial_tag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_joint_compiler_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_joint_tags,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_compiler_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_compiler_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_physical_owners_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_compiler_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_joint_physical_owners_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_joint_compiler_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped_joint_physical_owners_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_handler_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_joint_compiler_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_joint_physical_owners_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_compiler_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped_joint_physical_owners_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_compiler_initial_tag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordOwnerLineage
/-! Actual inactive or established Beacon record dispatch preserves the exact initial-receive lineage flag jointly with the full returned Beacon, reply, attempted frames and reached state. The original selected owner and same shell publication remain internal. -/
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

/-- Inactive physical Beacon storage has no receive lineage; established storage uses exactly its actual kernel flag, independently of attempts. -/
def recordBeaconInitialClass (beacon : Records.RecordBeacon) : Bool :=
  match beacon.1 with
  | .inactive _ => false
  | .established _ kernel => initialReceiveLineage kernel

/-- Actual selected-owner dispatch and SAME-shell Beacon publication keep the exact entering flag with every returned field and reached view. -/
theorem record_erased_beacon_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordBeaconInitialClass result.1.1.2, result)) <$>
      erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before =
    (fun result => (recordBeaconInitialClass beacon, result)) <$>
      erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before := by
  rcases beacon with ⟨phase, attempts⟩
  cases phase with
  | inactive phase => cases query <;> rfl
  | established shell kernel =>
    have law := record_erased_owner_initial_tag keep kdf world stop direction position reserve
      shell.identityKeyId decode query (recordBeaconSelected shell kernel attempts) frames before
    have mapped := congrArg (fun work =>
      (fun tagged => (tagged.1, (((tagged.2.1.1.1,
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell
          tagged.2.1.1.2.kernel, tagged.2.1.1.2.rawAttempts)), tagged.2.1.2), tagged.2.2))) <$> work) law
    simpa only [erasedRecordBeaconQuery, recordBeaconArguments, recordBeaconSelected,
      recordBeaconInitialClass, Functor.map_map] using mapped

/-- Compiler transport retains the SAME whole Beacon result and returned replay jointly with its actual entering flag. -/
theorem record_erased_beacon_compiled_initial_tag {Kept R : Type} (keep : Pqxdh.Bytes → Kept)
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    (fun result => (recordBeaconInitialClass result.1.1.1.2, result)) <$>
      (simulateQ reduction (erasedRecordBeaconQuery keep kdf world stop direction position reserve
        decode query beacon frames before)).run replay =
    (fun result => (recordBeaconInitialClass beacon, result)) <$>
      (simulateQ reduction (erasedRecordBeaconQuery keep kdf world stop direction position reserve
        decode query beacon frames before)).run replay := by
  have law := record_erased_beacon_initial_tag keep kdf world stop direction position reserve
    decode query beacon frames before
  have mapped := congrArg (fun work => StateT.run (simulateQ reduction work) replay) law
  have reassociated := congrArg (fun work =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$> work) mapped
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using reassociated

/-- Actual complete Beacon records preserve the exact entering phase/kernel flag jointly with the full dynamic reply, Beacon state, frames and compiler result. -/
theorem record_beacon_compiled_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordBeaconArguments (source := source) kdf world direction position frameDecode query beacon (slotView direction position before)
    (fun result => (recordBeaconInitialClass result.1.1.1.2, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.beaconRecords reserve frameDecode query).run beacon).run frames).run before))).run (next, replay)
      ) =
    (fun result => (recordBeaconInitialClass beacon, result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode query beacon frames
          (slotView direction position before))).run (next, replay.1, receiveView keep replay.2)
      ) := by
  dsimp only
  rw [record_beacon_compiled keep direction position fits decode crypto kdf world stop reserve
    frameDecode query beacon frames before next replay]
  exact record_erased_beacon_compiled_initial_tag keep (erasedKnownReduction keep decode crypto)
    kdf world stop direction position reserve frameDecode query beacon frames (slotView direction position before)
    (next, replay.1, receiveView keep replay.2)

/-- Actual complete Beacon records preserve the exact entering phase/kernel flag jointly with the full dynamic reply, Beacon state, frames and compiler result. -/
theorem record_beacon_compiled_stamped_initial_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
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
    (fun result => (recordBeaconInitialClass result.1.1.1.2, result)) <$>
      (
      Prod.map
        (Prod.map (Prod.map (Prod.map (recordOwnerReplyViewAt keep arguments query) id) id) (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            ((((Records.beaconRecords reserve frameDecode query).run beacon).run frames).run before))).run (next, replay)
      ) =
    (fun result => (recordBeaconInitialClass beacon, result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (erasedRecordBeaconQuery (source := source) keep kdf world stop direction position reserve frameDecode query beacon frames
          (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  dsimp only
  rw [record_beacon_compiled_stamped keep stamp respects direction position fits decode crypto kdf world
    stop reserve frameDecode query beacon frames before next replay]
  exact record_erased_beacon_compiled_initial_tag keep (erasedStampedKnownReduction keep stamp decode crypto)
    kdf world stop direction position reserve frameDecode query beacon frames (slotView direction position before)
    (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconInitialClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconInitialClass
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped_initial_tag


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconInitialClass includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialReceiveLineage]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_owner_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordCompilerBase
/-! Original raw-owner dispatch and Beacon handling preserve physical-table provenance jointly with their SAME complete result. The exact entering and returned Beacon chain class is joined on that one computation, without independent supported executions or caller certificates. -/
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

/-- Two local tags are joined algebraically on the SAME computation and its SAME entire result. No independently supported outputs are paired. -/
theorem record_joint_tags {I A T U : Type} {spec : OracleSpec I} (work : OracleComp spec A)
    (left : A → T) (right : A → U) (fixedLeft : T) (fixedRight : U)
    (leftHeld : (fun actual => (left actual, actual)) <$> work =
      (fun actual => (fixedLeft, actual)) <$> work)
    (rightHeld : (fun actual => (right actual, actual)) <$> work =
      (fun actual => (fixedRight, actual)) <$> work) :
    (fun actual => ((left actual, right actual), actual)) <$> work =
    (fun actual => ((fixedLeft, fixedRight), actual)) <$> work := by
  have first := congrArg (fun taggedWork =>
    (fun tagged => ((tagged.1, right tagged.2), tagged.2)) <$> taggedWork) leftHeld
  have second := congrArg (fun taggedWork =>
    (fun tagged => ((fixedLeft, tagged.1), tagged.2)) <$> taggedWork) rightHeld
  simp only [Functor.map_map] at first second
  exact first.trans second

/-- The actual raw admission/decoder/valid-frame branches compute finite preparation internally and retain the entering physical table. -/
theorem record_raw_prepared_physical_owners
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata) (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (source := source) (recordRawPrepared kdf world direction position decode raw owner before).2 =
      recordPhysicalOwners (source := source) before := by
  unfold recordRawPrepared
  split
  · rfl
  · cases decode raw with
    | none => rfl
    | some frame =>
      dsimp only
      split
      · exact record_prepared_physical_owners kdf world direction position
          (RawCtxChainReceive.normalBegin owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩) before
      · rfl

/-- Complete original raw receive publishes the SAME returned kernel/reply and raw-attempt update while preserving the SAME reached physical table and full state. -/
theorem record_raw_receive_physical_owners_tag {Kept : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (decode : RawCtxReceive.FrameDecoder)
    (raw : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners (source := source) result.2, result)) <$>
      erasedRecordRawReceive (Kept := Kept) kdf world direction position decode raw owner frames before =
    (fun result => (recordPhysicalOwners (source := source) before, result)) <$>
      erasedRecordRawReceive (Kept := Kept) kdf world direction position decode raw owner frames before := by
  let prepared := recordRawPrepared kdf world direction position decode raw owner before
  have table := record_stage_physical_owners_tag (Kept := Kept) prepared.1 frames prepared.2
  simp only [prepared, record_raw_prepared_physical_owners] at table
  have joined := congrArg (fun work => (fun tagged =>
    (tagged.1, ((recordOwnerPublish owner tagged.2.1.1, tagged.2.1.2), tagged.2.2))) <$> work) table
  simp only [erasedRecordRawReceive, Functor.map_map] at joined ⊢
  convert joined using 1

/-- Actual owner-query dispatch internally chooses original send or raw receive, retaining the physical table jointly with its actual dependent reply, owner, frames and full state. -/
theorem record_owner_physical_owners_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners (source := source) result.2, result)) <$>
      erasedRecordOwnerQuery keep kdf world stop direction position reserve sender decode query owner frames before =
    (fun result => (recordPhysicalOwners (source := source) before, result)) <$>
      erasedRecordOwnerQuery keep kdf world stop direction position reserve sender decode query owner frames before := by
  cases query with
  | inl plaintext =>
    dsimp only [erasedRecordOwnerQuery, RecordOwnerReplyAt, recordOwnerArguments]
    have cells := congrArg (simulateQ (evaluateCells kdf world stop direction position))
      (record_send_owner_physical_owners_tag reserve sender plaintext owner frames before)
    simp only [simulateQ_map] at cells
    have retained := congrArg (simulateQ (retainedKnownQuery keep)) cells
    simpa only [simulateQ_map] using retained
  | inr raw =>
    dsimp only [erasedRecordOwnerQuery, RecordOwnerReplyAt, recordOwnerArguments]
    exact record_raw_receive_physical_owners_tag kdf world direction position decode raw owner frames before

/-- Actual inactive or established Beacon handling retains entering physical-table provenance with the SAME shell, returned kernel/attempts, dependent reply, frames and charged state. -/
theorem record_beacon_physical_owners_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners (source := source) result.2, result)) <$>
      erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before =
    (fun result => (recordPhysicalOwners (source := source) before, result)) <$>
      erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before := by
  rcases beacon with ⟨phase, attempts⟩
  cases phase with
  | inactive phase => cases query <;> rfl
  | established shell kernel =>
    have ownerTable := record_owner_physical_owners_tag keep kdf world stop direction position reserve
      shell.identityKeyId decode query (recordBeaconSelected shell kernel attempts) frames before
    have joined := congrArg (fun work => (fun tagged =>
      (tagged.1, (((tagged.2.1.1.1,
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell tagged.2.1.1.2.kernel,
          tagged.2.1.1.2.rawAttempts)), tagged.2.1.2), tagged.2.2))) <$> work) ownerTable
    simp only [erasedRecordBeaconQuery, Functor.map_map] at joined ⊢
    convert joined using 1
    rfl

/-- Physical-table provenance and exact returned Beacon chain class are joint on the SAME full actual Beacon computation, with both local facts discharged internally. -/
theorem record_beacon_joint_physical_owners_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => ((recordPhysicalOwners (source := source) result.2, recordBeaconInitialClass result.1.1.2), result)) <$>
      erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before =
    (fun result => ((recordPhysicalOwners (source := source) before, recordBeaconInitialClass beacon), result)) <$>
      erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before := by
  exact record_joint_tags
    (erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before)
    (fun actual => recordPhysicalOwners (source := source) actual.2) (fun actual => recordBeaconInitialClass actual.1.1.2)
    (recordPhysicalOwners (source := source) before) (recordBeaconInitialClass beacon)
    (record_beacon_physical_owners_tag keep kdf world stop direction position reserve decode query beacon frames before)
    (record_erased_beacon_initial_tag keep kdf world stop direction position reserve decode query beacon frames before)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_joint_tags' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_joint_tags
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_physical_owners_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_physical_owners_initial_tag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_joint_tags includes [
  Functor.map_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_physical_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_prepared_physical_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_receive_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_owner_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_physical_owners_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_joint_tags,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_beacon_initial_tag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

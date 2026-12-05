-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordFlowBase
/-! The original finite receive preparation and opening/publication callbacks retain the entering physical owner table jointly with their SAME complete result. No caller whole-execution or table-stability certificate is supplied. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual original finite preparation retains the physical table through every charged KDF step, using its original termination measure. -/
theorem record_prepared_physical_owners (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) :
    recordPhysicalOwners (recordPreparedState kdf world direction position effect before).2 =
      recordPhysicalOwners before := by
  induction effect, before using recordPreparedState.induct kdf world direction position with
  | case1 before entry context => rw [recordPreparedState]
  | case2 before pending => rw [recordPreparedState]
  | case3 before pending ih =>
    rw [recordPreparedState, ih, record_kdf_physical_owners]

/-- The literal decrypted-reply wrapper preserves the actual physical table jointly with the full dependent reply, unchanged frames and opening accounting. -/
theorem record_decrypted_physical_owners_tag {Kept : Type}
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordDecrypted (Kept := Kept) input).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordDecrypted (Kept := Kept) input).run frames).run before) := by
  have joined := congrArg (fun work => (fun tagged =>
    (tagged.1, ((recordPayloadDecrypted input.material input.context.frame.sender input.sequence tagged.2.1,
      frames), tagged.2.2))) <$> work)
    (record_opening_physical_owners_tag (Kept := Kept) input before)
  simp only [erasedRecordDecrypted, StateT.run, Functor.map_map] at joined ⊢
  convert joined using 1

/-- The actual pending getter selects None or the SAME actual decrypted callback internally; both paths retain the physical table and full result. -/
theorem record_receive_open_physical_owners_tag {Kept : Type}
    (pending : Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordReceiveOpen (Kept := Kept) pending).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordReceiveOpen (Kept := Kept) pending).run frames).run before) := by
  unfold erasedRecordReceiveOpen
  generalize argumentsEq : Records.recordArguments pending = arguments
  cases arguments with
  | none => rfl
  | some input => exact record_decrypted_physical_owners_tag input frames before

/-- Original optional opening completion/publication changes the returned kernel and reply while retaining the SAME reached physical table and full state. -/
theorem record_publication_physical_owners_tag {Kept : Type}
    (pending : Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordPublication (Kept := Kept) pending).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordPublication (Kept := Kept) pending).run frames).run before) := by
  have joined := congrArg (fun work => (fun tagged =>
    (tagged.1, ((erasedRecordNormalFinish pending tagged.2.1.1, tagged.2.1.2), tagged.2.2))) <$> work)
    (record_receive_open_physical_owners_tag (Kept := Kept) pending frames before)
  simp only [erasedRecordPublication, StateT.run_map, Functor.map_map] at joined ⊢
  convert joined using 1

/-- Rejected and opening-requested stages retain the entering table jointly with every actual result, frame and charged state. -/
theorem record_stage_physical_owners_tag {Kept : Type}
    (stage : Kernel ⊕ Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordStage (Kept := Kept) stage).run frames).run before) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordStage (Kept := Kept) stage).run frames).run before) := by
  cases stage with
  | inl rejected => rfl
  | inr pending => exact record_publication_physical_owners_tag pending frames before

/-- Actual finite preparation and its SAME reached opening/publication stage supply physical-table provenance internally, keeping the complete original result. -/
theorem record_prepared_stage_physical_owners_tag {Kept : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    let prepared := recordPreparedState kdf world direction position effect before
    (fun result => (recordPhysicalOwners result.2, result)) <$>
      (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2) =
    (fun result => (recordPhysicalOwners before, result)) <$>
      (((erasedRecordStage (Kept := Kept) prepared.1).run frames).run prepared.2) := by
  dsimp only
  rw [record_stage_physical_owners_tag, record_prepared_physical_owners]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_physical_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_physical_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_physical_owners_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_stage_physical_owners_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_stage_physical_owners_tag

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_physical_owners includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPreparedState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_kdf_physical_owners]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPayloadDecrypted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_physical_owners_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordNormalFinish]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publication_physical_owners_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordStage]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_stage_physical_owners_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_physical_owners,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_stage_physical_owners_tag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

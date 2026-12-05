-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPublishBase
/-! Literal physical Beacon publication transports the current owner view when its local optional class lookups agree. These local facts must be supplied internally at actual physical endpoints; old WordReads retain EACH OWN saved before. -/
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

/-- The literal viewed publication retains the SAME reached state, all attempted frames, and the actual returned phase/attempt coordinates. -/
def publishViewedBeaconRecord (owner : Nat) (storage : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let server := before.1.1.1
  let record := Records.produceRecord (PqxdhDeploymentNative.beaconTag owner) frames
    {server.world.world with
      owners := server.world.world.owners.set owner storage.1
      ownerRaw := Function.update server.world.world.ownerRaw owner storage.2}
  ((({server with world := {server.world with world := record}}, before.1.1.2), before.1.2), before.2)

/-- The exact erasure bit depends only on the optional physical phase class, never on attempts or a guessed lineage index. -/
theorem record_erase_completed_phase_lookup (direction : Direction) (position : Nat)
    (before : Native n source P) (owner : RegistrationNativeBeaconFrontend.Owner source) :
    eraseCompletedFor direction position before owner =
      if initialSite direction position then
        (recordPhaseInitialClass <$> before.server.world.world.owners[owner.worldOwner]?).getD false
      else false := by
  unfold eraseCompletedFor
  split
  · cases found : before.server.world.world.owners[owner.worldOwner]? with
    | none => rfl
    | some phase => cases phase <;> rfl
  · rfl

/-- A local optional-class equation transports this actual publication's completion flag; the physical endpoint must supply the equation internally. -/
theorem record_publish_beacon_erase_flag (direction : Direction) (position : Nat)
    (owner : Nat) (storage : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (frontend : RegistrationNativeBeaconFrontend.Owner source)
    (sameClass : recordPhaseInitialClass <$>
        (before.1.1.server.world.world.owners.set owner storage.1)[frontend.worldOwner]? =
      recordPhaseInitialClass <$> before.1.1.server.world.world.owners[frontend.worldOwner]?) :
    eraseCompletedFor direction position (Records.publishBeaconRecord owner storage frames before).1.1 frontend =
      eraseCompletedFor direction position before.1.1 frontend := by
  rw [record_erase_completed_phase_lookup, record_erase_completed_phase_lookup]
  change (if initialSite direction position then
      (recordPhaseInitialClass <$> (before.1.1.server.world.world.owners.set owner storage.1)[frontend.worldOwner]?).getD false
    else false) = _
  rw [sameClass]

/-- Current Native views and the full physical publication commute under internally owed local lookup facts; EVERY old WordRead keeps its OWN saved before. -/
theorem slotView_publishBeaconRecord (direction : Direction) (position : Nat)
    (owner : Nat) (storage : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK)
    (sameClasses : ∀ index : Nat, recordPhaseInitialClass <$>
        (before.1.1.server.world.world.owners.set owner storage.1)[index]? =
      recordPhaseInitialClass <$> before.1.1.server.world.world.owners[index]?) :
    slotView direction position (Records.publishBeaconRecord owner storage frames before) =
      publishViewedBeaconRecord (source := source) owner storage frames (slotView direction position before) := by
  have owners : beaconOwnerView direction position (Records.publishBeaconRecord owner storage frames before).1.1 =
      beaconOwnerView direction position before.1.1 := by
    funext frontend
    unfold beaconOwnerView
    rw [record_publish_beacon_erase_flag direction position owner storage frames before frontend (sameClasses frontend.worldOwner)]
  exact congrArg (fun ownerView =>
    ((((Records.publishBeaconRecord owner storage frames before).1.1.server,
      before.1.1.beacons.map ownerView, before.1.1.parsedAccepts, before.1.1.roots, before.1.1.platform),
      before.1.2.1, before.1.2.2.map (wordReadView direction position)), before.2)) owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedBeaconRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedBeaconRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erase_completed_phase_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erase_completed_phase_lookup
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publish_beacon_erase_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publish_beacon_erase_flag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishBeaconRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishBeaconRecord

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedBeaconRecord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.produceRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publish_beacon_erase_flag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erase_completed_phase_lookup]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_publishBeaconRecord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_publish_beacon_erase_flag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

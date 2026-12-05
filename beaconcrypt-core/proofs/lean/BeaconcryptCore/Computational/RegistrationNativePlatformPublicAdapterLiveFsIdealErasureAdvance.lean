-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedInstall
/-! The actual owner advance can update only an inactive physical slot. Its original legality, administrative charge, reply and reached current mask are preserved without a frontend alias condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal original owner-advance decision, including every absent, established and illegal branch. -/
def advanceRecord (owner : Nat) (phase : InactivePhase) (before : RecordState n) : Bool × RecordState n :=
  match before.owners[owner]? with
  | some (.inactive previous) =>
    if PqxdhRecordLiftWorld.LegalAdvance previous phase then
      (true, {before with owners := before.owners.set owner (.inactive phase)})
    else (false, before)
  | _ => (false, before)

/-- The actual raw capability has exactly this complete pure reply/state result. -/
theorem advance_capability_run (owner : Nat) (phase : InactivePhase) (before : RecordState n) :
    (capability (.advanceOwner owner phase)).run before = pure (advanceRecord owner phase before) := by
  simp only [capability, StateT.run]
  unfold advanceRecord
  cases found : before.owners[owner]? with
  | none => rfl
  | some current => cases current with
    | established shell kernel => rfl
    | inactive previous =>
      dsimp only
      split <;> rfl

/-- Changing an actually inactive physical entry to another inactive phase preserves every initial lineage flag. -/
theorem physical_lineage_set_inactive (owners : PhysicalOwnersType n) (owner : Nat)
    (previous phase : InactivePhase) (found : owners[owner]? = some (.inactive previous)) (index : Nat) :
    physicalInitialLineage (n := n) (owners.set owner (.inactive phase)) index =
      physicalInitialLineage (n := n) owners index := by
  by_cases same : owner = index
  · subst index
    have below : owner < owners.length := (List.getElem?_eq_some_iff.mp found).1
    simp only [physicalInitialLineage, List.getElem?_set_self below, found]
  · simp only [physicalInitialLineage, List.getElem?_set_ne same]

/-- Actual advance never creates or removes an established initial lineage, with no phase or lookup promise. -/
theorem physical_lineage_advance (before : RecordState n) (owner : Nat) (phase : InactivePhase) (index : Nat) :
    physicalInitialLineage (n := n) (advanceRecord owner phase before).2.owners index =
      physicalInitialLineage (n := n) before.owners index := by
  unfold advanceRecord
  cases found : before.owners[owner]? with
  | none => rfl
  | some current => cases current with
    | established shell kernel => rfl
    | inactive previous =>
      dsimp only
      split
      · exact physical_lineage_set_inactive before.owners owner previous phase found index
      · rfl

/-- Every saved application mask uses its actual current table, whose flag is unchanged by raw advance. -/
theorem erase_completed_advance (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : Nat) (phase : InactivePhase) (current : RegistrationNativeBeaconFrontend.Owner source) :
    eraseCompletedFor direction position {before with server := {before.server with world :=
      {before.server.world with world := (advanceRecord owner phase before.server.world.world).2}}} current =
      eraseCompletedFor direction position before current := by
  change (if initialSite direction position then
    physicalInitialLineage (n := n) (advanceRecord owner phase before.server.world.world).2.owners current.worldOwner
    else false) = (if initialSite direction position then
      physicalInitialLineage (n := n) before.server.world.world.owners current.worldOwner else false)
  rw [physical_lineage_advance]

/-- The actual raw advancement preserves all owner projections and changes only the retained full server field. -/
theorem nativeView_advance_record (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : Nat) (phase : InactivePhase) :
    nativeView direction position {before with server := {before.server with world :=
      {before.server.world with world := (advanceRecord owner phase before.server.world.world).2}}} =
      replaceViewedServer (source := source)
        {before.server with world := {before.server.world with world :=
          (advanceRecord owner phase before.server.world.world).2}}
        (nativeView direction position before) := by
  have mapped : before.beacons.map (beaconOwnerView direction position {before with server :=
      {before.server with world := {before.server.world with world :=
        (advanceRecord owner phase before.server.world.world).2}}}) =
      before.beacons.map (beaconOwnerView direction position before) := by
    apply List.map_congr_left
    intro current _
    simp only [beaconOwnerView, erase_completed_advance]
  simp only [nativeView, replaceViewedServer, mapped]

/-- Canonical raw advancement runs the original decision on the retained physical world. -/
def erasedAdvanceRaw (owner : Nat) (phase : InactivePhase) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) Bool := fun before =>
  let advanced := advanceRecord owner phase before.1.1.1.world.world
  let after := replaceViewedServer (source := source)
    {before.1.1.1 with world := {before.1.1.1.world with world := advanced.2}} before.1.1
  pure (advanced.1, commitViewedNative (source := source) after before)

/-- Actual raw world advancement retains the same reply and full projected reached state. -/
theorem advance_raw_view (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (owner : Nat) (phase : InactivePhase) :
    Prod.map id (slotView direction position) <$>
        (worldWork (capability (.advanceOwner owner phase))).run before =
      (erasedAdvanceRaw (source := source) owner phase).run (slotView direction position before) := by
  have called : capability (.advanceOwner owner phase) before.1.1.server.world.world =
      pure (advanceRecord owner phase before.1.1.server.world.world) :=
    advance_capability_run owner phase before.1.1.server.world.world
  simp only [worldWork, nativeWork, StateT.run, called, map_pure, erasedAdvanceRaw]
  exact congrArg (fun after : NativeViewType n source P =>
    (pure ((advanceRecord owner phase before.1.1.server.world.world).1,
      commitViewedNative (source := source) after (slotView direction position before)) :
      OracleComp ServiceSpec (Bool × SlotViewType n source P KemSK)))
    (nativeView_advance_record direction position before.1.1 owner phase)

/-- Canonical advancement keeps the original charge before the actual capability and current-only mask. -/
def erasedAdvanceWord (owner : Nat) (phase : InactivePhase) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) Bool := fun before =>
  Prod.map id (maskViewedSlot (source := source)) <$>
    (erasedAdvanceRaw (source := source) owner phase).run (chargeViewedSlotKind (source := source) .administrative before)

/-- Every actual charged/masked advancement, including abort, preserves original reply and full projected reached state. -/
theorem advance_word_view (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (owner : Nat) (phase : InactivePhase) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries
          (.inr (.advanceOwner owner phase))).run before =
      (erasedAdvanceWord (source := source) owner phase).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
    finish_native_map, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries]
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects
  dsimp only [PqxdhRecordLiftInterface.effectKind]
  rw [world_work_charge, advance_raw_view, slotView_charge_kind]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advanceRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advanceRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_capability_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_capability_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_set_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_set_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_advance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erase_completed_advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erase_completed_advance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_advance_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_advance_record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAdvanceRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAdvanceRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_raw_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_raw_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAdvanceWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAdvanceWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_word_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAdvanceWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.chargeViewedSlotKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advanceRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedSlot]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_word_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.advance_raw_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_charge_kind]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecord
/-! Native and saved Word snapshots retain every coordinate except the designated initial completion's application suffix. Its mask reads the actual owner's stored receive-lineage metadata at that same snapshot. Operational correctness of the mask and all upper query laws are proved separately; no caller classifier or history certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native WordRead WordState State Kernel)

/-- The initial completion can carry selected plaintext only at the first Server-to-Beacon site. -/
def initialSite (direction : Direction) (position : Nat) : Bool :=
  decide ((direction, position) = (.serverToBeacon, 0))

/-- The actual stored receive chain retains an explicit selected-root lineage constructor. -/
def initialReceiveLineage (kernel : Kernel) : Bool :=
  match kernel.receive_chain with
  | (.serverToBeacon, .lineage _) => true
  | _ => false

/-- Select the completion through that owner's actual physical record slot at this same snapshot. -/
def eraseCompletedFor {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) : Bool :=
  if initialSite direction position then
    match before.server.world.world.owners[owner.worldOwner]? with
    | some (.established _ kernel) => initialReceiveLineage kernel
    | _ => false
  else false

/-- Keep every other phase verbatim and map only the designated completed application to length. -/
def beaconPhaseView (erase : Bool) (before : RegistrationNativeBeaconFrontend.Phase) :
    RegistrationNativeBeaconFrontend.Phase ⊕ (pqxdh.BeaconEstablished × session.SessionBinding × Nat) :=
  match before with
  | .established completed =>
    if erase then .inr (completed.control, completed.binding, completed.application.length)
    else .inl before
  | _ => .inl before

/-- All key/identity/owner/history coordinates are retained beside the explicit phase view. -/
def beaconOwnerView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :=
  (owner.pin, owner.identitySeed, owner.prekeyScalar, owner.prekeyPublic, owner.kemHandle,
    owner.kemPublic, owner.worldOwner, beaconPhaseView (eraseCompletedFor direction position before owner) owner.phase,
    owner.edHistory)

/-- Retain the complete server/environment, parsed counter, root table and arbitrary platform state. -/
def nativeView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) :=
  (before.server, before.beacons.map (beaconOwnerView direction position before),
    before.parsedAccepts, before.roots, before.platform)

/-- Each saved root-read receipt uses its own saved Native state and physical owner table. -/
def wordReadView {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : WordRead n source P KemSK) :=
  (nativeView direction position before.before.1, before.before.2, before.original, before.word, before.reply)

/-- Current Native state and saved Native snapshots are mapped independently; provider state remains literal. -/
def wordView {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : WordState n source P KemSK) :=
  (nativeView direction position before.1, before.2.1, before.2.2.map (wordReadView direction position))

/-- The original root cache remains a complete unchanged coordinate. -/
def slotView {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :=
  (wordView direction position before.1, before.2)

/-- The entire actual server/environment is retained by the native view. -/
theorem nativeView_server {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) :
    (nativeView direction position before).1 = before.server := rfl

/-- The arbitrary platform state is retained verbatim by the native view. -/
theorem nativeView_platform {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) :
    (nativeView direction position before).2.2.2.2 = before.platform := rfl

/-- A saved receipt never borrows the current Native state's owner table. -/
theorem wordReadView_before {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : WordRead n source P KemSK) :
    (wordReadView direction position before).1 = nativeView direction position before.before.1 := rfl

/-- Recover the concrete codomain of an already defined field projection. -/
abbrev ViewType {S V : Type} (_projection : S → V) : Type := V

/-- The slot view has a fixed concrete carrier at every direction and position. -/
abbrev SlotViewType (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  ViewType (slotView (n := n) (source := source) (P := P) (KemSK := KemSK) .serverToBeacon 0)

/-- The original platform coordinate can be read directly from the projected state. -/
def viewedPlatform {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : SlotViewType n source P KemSK) : P := before.1.1.2.2.2.2

/-- Replacing only platform state retains the complete current and saved projected coordinates. -/
def replaceViewedPlatform {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (after : P) (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  (((before.1.1.1, before.1.1.2.1, before.1.1.2.2.1, before.1.1.2.2.2.1, after),
    before.1.2.1, before.1.2.2), before.2)

/-- The projected platform value is the exact actual entering platform state. -/
theorem viewedPlatform_slotView {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    viewedPlatform (source := source) (slotView direction position before) = before.1.1.platform := rfl

/-- The actual platform commit commutes with the complete current and saved slot view. -/
theorem slotView_commitPlatform {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (after : P) (before : State n source P KemSK) :
    slotView direction position (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commitPlatform after before) =
      replaceViewedPlatform (source := source) after (slotView direction position before) := rfl

/-- Canonical platform work runs the same original free computation from the retained platform coordinate. -/
noncomputable def erasedPlatformWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT P ProbComp A) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A := fun before =>
  (fun result => (result.1, replaceViewedPlatform result.2 before)) <$>
    simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ctxQueries
      (simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin (work.run (viewedPlatform before)))

/-- Actual platform work has one exact reply and complete projected reached-state equality. -/
theorem platform_work_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (direction : Direction) (position : Nat) (work : StateT P ProbComp A) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork work).run before =
      (erasedPlatformWork (source := source) work).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork, erasedPlatformWork, StateT.run,
    Functor.map_map]
  rfl

#guard_full_output_values nativeView includes [beaconOwnerView, List.map]
#guard_full_output_values wordView includes [nativeView, wordReadView, List.map]
#guard_full_output_values eraseCompletedFor includes [initialSite, initialReceiveLineage]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialSite' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialSite
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialReceiveLineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialReceiveLineage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseCompletedFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseCompletedFor
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beaconPhaseView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beaconPhaseView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beaconOwnerView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beaconOwnerView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.wordReadView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.wordReadView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.wordView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.wordView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_server
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_platform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.wordReadView_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.wordReadView_before
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.SlotViewType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.SlotViewType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedPlatform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedPlatform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedPlatform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedPlatform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedPlatform_slotView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedPlatform_slotView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_commitPlatform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_commitPlatform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPlatformWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPlatformWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_work_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_work_view

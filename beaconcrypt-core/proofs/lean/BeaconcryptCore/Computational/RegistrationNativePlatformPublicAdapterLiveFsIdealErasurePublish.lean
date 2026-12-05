-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureAdvance
/-! A newly published completion retains its raw application on known/unmasked branches and only its suffix length on the selected masked branch. Every other owner and Native coordinate remains literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}

/-- Keep the full application when unmasked and its suffix length when selected. -/
def applicationView (erase : Bool) (application : Slice U8) : Slice U8 ⊕ Nat :=
  if erase then .inr application.val.length else .inl application

/-- Construct the exact completed phase representation from the appropriate raw-or-length application carrier. -/
def publishedPhaseView (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding)
    (application : Slice U8 ⊕ Nat) : RegistrationNativeBeaconFrontend.Phase ⊕
      (pqxdh.BeaconEstablished × session.SessionBinding × Nat) :=
  match application with
  | .inl raw => .inl (.established ⟨control, binding, raw⟩)
  | .inr length => .inr (control, binding, length)

/-- Completed phase projection matches the dual application representation on both branches. -/
theorem phase_view_publication (erase : Bool) (control : pqxdh.BeaconEstablished)
    (binding : session.SessionBinding) (application : Slice U8) :
    beaconPhaseView erase (.established ⟨control, binding, application⟩) =
      publishedPhaseView control binding (applicationView erase application) := by
  cases erase <;> rfl

/-- Read the selected completion flag at the actual projected owner's physical coordinate. -/
def viewedEraseAt (direction : Direction) (position : Nat) (index : Nat)
    (before : NativeViewType n source P) : Bool :=
  match before.2.1[index]? with
  | none => false
  | some owner => if initialSite direction position then
      physicalInitialLineage (n := n) before.1.world.world.owners owner.2.2.2.2.2.2.1 else false

/-- The projected lookup keeps the same owner and the same current physical table. -/
theorem viewedEraseAt_nativeView (direction : Direction) (position index : Nat) (before : Native n source P) :
    viewedEraseAt (source := source) direction position index (nativeView direction position before) =
      (match before.beacons[index]? with
      | none => false
      | some owner => eraseCompletedFor direction position before owner) := by
  simp only [viewedEraseAt, nativeView, List.getElem?_map]
  cases found : before.beacons[index]? <;> rfl

/-- Replace only the completed phase coordinate of one projected owner. -/
def publishOwnerView (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding)
    (application : Slice U8 ⊕ Nat) (before : OwnerViewType n source P) : OwnerViewType n source P :=
  (before.1, before.2.1, before.2.2.1, before.2.2.2.1, before.2.2.2.2.1,
    before.2.2.2.2.2.1, before.2.2.2.2.2.2.1,
    publishedPhaseView control binding application, before.2.2.2.2.2.2.2.2)

/-- Publishing the same completion has exactly the projected owner result, with every nonapplication field retained. -/
theorem beaconOwnerView_published (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    beaconOwnerView direction position before {owner with
        phase := .established ⟨completed.control, completed.binding, completed.application⟩} =
      publishOwnerView (n := n) (source := source) (P := P) completed.control completed.binding
        (applicationView (eraseCompletedFor direction position before owner) completed.application)
        (beaconOwnerView direction position before owner) := by
  unfold beaconOwnerView publishOwnerView
  rw [phase_view_publication]
  rfl

/-- Actual absent-index behavior and every other projected owner are kept on publication. -/
def publishViewedCompletion (index : Nat) (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding)
    (application : Slice U8 ⊕ Nat) (before : NativeViewType n source P) : NativeViewType n source P :=
  match before.2.1[index]? with
  | none => before
  | some owner => (before.1, before.2.1.set index
      (publishOwnerView (n := n) (source := source) (P := P) control binding application owner),
      before.2.2.1, before.2.2.2.1, before.2.2.2.2)

/-- Exact publication factors through the actual raw-or-length application view, never an unconditional length-only carrier. -/
theorem nativeView_publish_completed (direction : Direction) (position : Nat) (before : Native n source P)
    (index : Nat) (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    nativeView direction position {before with beacons := publishCompleted index completed before.beacons} =
      publishViewedCompletion (source := source) index completed.control completed.binding
        (applicationView (viewedEraseAt (source := source) direction position index (nativeView direction position before))
          completed.application) (nativeView direction position before) := by
  rw [viewedEraseAt_nativeView]
  cases found : before.beacons[index]? with
  | none => simp only [publishCompleted, found, publishViewedCompletion, nativeView, List.getElem?_map, Option.map_none]
  | some owner =>
    simp only [publishCompleted, found]
    rw [nativeView_set_owner]
    simp only [setViewedOwner, projectNewOwner, publishViewedCompletion, nativeView, List.getElem?_map,
      found, Option.map_some]
    rw [beaconOwnerView_published]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.applicationView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.applicationView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishedPhaseView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishedPhaseView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.phase_view_publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.phase_view_publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedEraseAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedEraseAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedEraseAt_nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedEraseAt_nativeView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishOwnerView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishOwnerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beaconOwnerView_published' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beaconOwnerView_published

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedCompletion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_publish_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_publish_completed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishViewedCompletion includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishOwnerView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publishedPhaseView]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_publish_completed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.beaconOwnerView_published,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedEraseAt_nativeView]

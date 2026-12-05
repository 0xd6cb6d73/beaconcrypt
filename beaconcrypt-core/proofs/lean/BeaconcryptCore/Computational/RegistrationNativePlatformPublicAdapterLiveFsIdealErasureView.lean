-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureNative
/-! The actual public view query is computed from retained fields, including physical owner lookup, and its real uniform-mask state update commutes with the concrete Native and saved-snapshot view. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native State Kernel)

abbrev NativeViewType (n : Nat) (source : RegistrationNativeMldsa.Source) (P : Type) :=
  ViewType (nativeView (n := n) (source := source) (P := P) .serverToBeacon 0)

/-- Reconstruct the same physical kernel lookup from retained server and owner identifiers. -/
noncomputable def viewedKernel {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (before : NativeViewType n source P) : Option Kernel :=
  match owner with
  | .serverPeer identifier => before.1.world.world.server.bind fun server =>
      (server.records.server.peers identifier).map (·.kernel)
  | .beacon index => (before.2.1[index]?).bind fun beacon =>
      match before.1.world.world.owners[beacon.2.2.2.2.2.2.1]? with
      | some (.established _ current) => some current
      | _ => none

/-- The public roster retains exactly the original KEM public keys and handles. -/
def viewedRoster {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : NativeViewType n source P) : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster :=
  ⟨before.2.1.map (fun owner => owner.2.2.2.2.2.1), before.2.1.map (fun owner => owner.2.2.2.2.1)⟩

/-- The entire actual view reply is computed from the retained fields. -/
noncomputable def viewedView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : NativeViewType n source P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle :=
  ⟨before.2.2.1,
    fun scope => (viewedKernel (source := source)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle) before).map
        (fun current => current.control.send_sequence.val),
    viewedRoster (source := source) before,
    fun handle => (before.1.sessions[handle]?).join.map fun ready => before.2.2.2.1 ready.reference⟩

/-- The original uniform mask changes the retained server coordinate only. -/
def maskViewedNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : NativeViewType n source P) : NativeViewType n source P :=
  ({before.1 with world := {before.1.world with world :=
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskRecord before.1.world.world}},
    before.2.1, before.2.2.1, before.2.2.2.1, before.2.2.2.2)

/-- Saved Native snapshots, provider state and the entire root cache remain unchanged by this mask. -/
def maskViewedSlot {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  ((maskViewedNative (source := source) before.1.1, before.1.2.1, before.1.2.2), before.2)

theorem viewedKernel_nativeView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (before : Native n source P) :
    viewedKernel (source := source) owner (nativeView direction position before) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel owner before := by
  cases owner <;> simp only [viewedKernel, nativeView,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel, List.getElem?_map, Option.bind_map]
  rfl

theorem viewedRoster_nativeView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) :
    viewedRoster (source := source) (nativeView direction position before) =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.beacons := by
  simp only [viewedRoster, nativeView, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster,
    List.map_map]
  rfl

theorem viewedView_nativeView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) :
    viewedView (source := source) (nativeView direction position before) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view before := by
  simp only [viewedView, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view]
  simp only [viewedKernel_nativeView, viewedRoster_nativeView]
  rfl

theorem maskViewedNative_nativeView {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P) :
    maskViewedNative (source := source) (nativeView direction position before) =
      nativeView direction position (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative before) := rfl

/-- The canonical view query produces the original public reply and the complete projected masked state. -/
noncomputable def erasedViewWord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) :=
  fun before =>
    let current := maskViewedSlot (source := source) before
    pure (viewedView (source := source) current.1.1, current)

/-- The actual viewWord branch commutes with the erasure view without any invariant or caller frame. -/
theorem view_word_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.viewWord.run before =
      (erasedViewWord (source := source)).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.viewWord,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.viewQuery, erasedViewWord, StateT.run,
    simulateQ_pure, map_pure, maskViewedSlot, slotView, wordView]
  rw [maskViewedNative_nativeView, viewedView_nativeView]
  rfl

#guard_full_output_values viewedView includes [viewedKernel, viewedRoster]
#guard_full_output_values erasedViewWord includes [maskViewedSlot, viewedView]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.NativeViewType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.NativeViewType
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedKernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedRoster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedRoster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedSlot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedSlot
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedKernel_nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedKernel_nativeView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedRoster_nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedRoster_nativeView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedView_nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedView_nativeView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedNative_nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedNative_nativeView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedViewWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedViewWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.view_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.view_word_view

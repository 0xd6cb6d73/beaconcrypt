-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureOwners
/-! Refresh completion views through the actual inactive-only installer. Already erased suffixes remain lengths, newly hidden suffixes are mapped from available phase data, and the original charge/result/full reached state stay intact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Refine an available phase to its suffix length, retaining an already erased suffix verbatim. -/
def refreshPhaseView (erase : Bool)
    (before : RegistrationNativeBeaconFrontend.Phase ⊕
      (pqxdh.BeaconEstablished × session.SessionBinding × Nat)) :=
  match before with
  | .inl phase => beaconPhaseView erase phase
  | .inr completed => .inr completed

/-- A monotone completion mask can be computed from the prior view without recovering any suffix. -/
theorem refresh_phase_view (phase : RegistrationNativeBeaconFrontend.Phase) (old next : Bool)
    (monotone : old = true → next = true) :
    refreshPhaseView next (beaconPhaseView old phase) = beaconPhaseView next phase := by
  cases old <;> cases next <;> cases phase <;>
    first | rfl | exact False.elim (Bool.noConfusion (monotone rfl))

/-- Recompute only the completion phase coordinate, keeping all other owner metadata verbatim. -/
def refreshOwnerView (erase : Bool) (before : OwnerViewType n source P) : OwnerViewType n source P :=
  (before.1, before.2.1, before.2.2.1, before.2.2.2.1, before.2.2.2.2.1,
    before.2.2.2.2.2.1, before.2.2.2.2.2.2.1,
    refreshPhaseView erase before.2.2.2.2.2.2.2.1, before.2.2.2.2.2.2.2.2)

/-- The same owner under a monotone physical update has exactly the refined prior projection. -/
theorem refresh_owner_view (direction : Direction) (position : Nat) (before : Native n source P)
    (after : NativeServerType n source) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (monotone : eraseCompletedFor direction position before owner = true →
      eraseCompletedFor direction position {before with server := after} owner = true) :
    refreshOwnerView (n := n) (source := source) (P := P) (eraseCompletedFor direction position {before with server := after} owner)
        (beaconOwnerView direction position before owner) =
      beaconOwnerView direction position {before with server := after} owner := by
  unfold refreshOwnerView beaconOwnerView
  rw [refresh_phase_view owner.phase _ _ monotone]

/-- Refresh every stored completion against the actual new physical table without reconstructing erased bytes. -/
def refreshViewedServer (direction : Direction) (position : Nat) (after : NativeServerType n source)
    (before : NativeViewType n source P) : NativeViewType n source P :=
  (after, before.2.1.map (fun owner => refreshOwnerView (n := n) (source := source) (P := P)
    (if initialSite direction position then
      physicalInitialLineage (n := n) after.world.world.owners owner.2.2.2.2.2.2.1 else false) owner),
    before.2.2.1, before.2.2.2.1, before.2.2.2.2)

/-- Any monotone physical mask update factors through the prior full Native view. -/
theorem nativeView_refresh_server (direction : Direction) (position : Nat) (before : Native n source P)
    (after : NativeServerType n source)
    (monotone : ∀ owner ∈ before.beacons, eraseCompletedFor direction position before owner = true →
      eraseCompletedFor direction position {before with server := after} owner = true) :
    nativeView direction position {before with server := after} =
      refreshViewedServer (source := source) direction position after (nativeView direction position before) := by
  have mapped : before.beacons.map (beaconOwnerView direction position {before with server := after}) =
      before.beacons.map (fun owner => refreshOwnerView (n := n) (source := source) (P := P)
        (eraseCompletedFor direction position {before with server := after} owner)
        (beaconOwnerView direction position before owner)) := by
    apply List.map_congr_left
    intro owner member
    exact (refresh_owner_view direction position before after owner (monotone owner member)).symm
  change (after, before.beacons.map (beaconOwnerView direction position {before with server := after}),
    before.parsedAccepts, before.roots, before.platform) = _
  rw [mapped]
  simp only [refreshViewedServer, nativeView, List.map_map]
  rfl

/-- Actual installation cannot remove any existing initial receive-lineage physical owner. -/
theorem physical_lineage_install_mono (before : RecordState n) (owner : Nat) (shell : BeaconShell)
    (kernel : Kernel) (index : Nat)
    (held : physicalInitialLineage (n := n) before.owners index = true) :
    physicalInitialLineage (n := n) (installBeaconKernel owner shell kernel before).2.owners index = true := by
  unfold installBeaconKernel
  dsimp only
  split
  · rename_i ready
    by_cases affected : owner = index
    · subst index
      have absent : physicalInitialLineage (n := n) before.owners owner = false := by
        change beaconReady before owner = true at ready
        unfold beaconReady at ready
        unfold physicalInitialLineage
        cases found : before.owners[owner]? with
        | none => rfl
        | some phase => cases phase with
          | inactive previous => rfl
          | established oldShell oldKernel => simp only [found] at ready; contradiction
      exact False.elim (Bool.noConfusion (absent.symm.trans held))
    · simpa only [physicalInitialLineage, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
        List.getElem?_set_ne affected] using held
  · exact held

/-- The selected completion flag is monotone through the actual charge and inactive-only installation. -/
theorem erase_completed_install_mono (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (current : RegistrationNativeBeaconFrontend.Owner source)
    (held : eraseCompletedFor direction position before current = true) :
    eraseCompletedFor direction position {before with server := {before.server with world :=
      {before.server.world with world := (installBeaconKernel owner shell kernel before.server.world.world).2}}}
      current = true := by
  change (if initialSite direction position then
    physicalInitialLineage (n := n) before.server.world.world.owners current.worldOwner else false) = true at held
  change (if initialSite direction position then
    physicalInitialLineage (n := n) (installBeaconKernel owner shell kernel before.server.world.world).2.owners
      current.worldOwner else false) = true
  split at held
  · rename_i site
    simp only [site, ite_true]
    exact physical_lineage_install_mono before.server.world.world owner shell kernel current.worldOwner held
  · contradiction

/-- The actual charged installation refreshes prior owner views without a caller phase or alias condition. -/
theorem nativeView_installed_refresh (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) :
    nativeView direction position {before with server := {before.server with world :=
      {before.server.world with world := (installBeaconKernel owner shell kernel before.server.world.world).2}}} =
      refreshViewedServer (source := source) direction position
        {before.server with world := {before.server.world with world :=
          (installBeaconKernel owner shell kernel before.server.world.world).2}}
        (nativeView direction position before) := by
  apply nativeView_refresh_server
  intro current _ held
  exact erase_completed_install_mono direction position before owner shell kernel current held

/-- Canonical typed installation uses the same physical world and refreshes the actual reached owner views. -/
noncomputable def erasedInstallWord (direction : Direction) (position : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) Bool := fun before =>
  let installed := installBeaconKernel owner shell kernel before.1.1.1.world.world
  let after := refreshViewedServer (source := source) direction position
    {before.1.1.1 with world := {before.1.1.1.world with world := installed.2}} before.1.1
  pure (installed.1, maskViewedSlot (source := source) (commitViewedNative (source := source) after before))

/-- Actual typed installation has the same original reply and full projected reached state at every site and input state. -/
theorem install_word_view (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) :
    Prod.map id (slotView direction position) <$> (beaconInstallWord owner shell kernel).run before =
      (erasedInstallWord (source := source) direction position owner shell kernel).run
        (slotView direction position before) := by
  rw [install_word_run]
  simp only [map_pure, erasedInstallWord, StateT.run]
  exact congrArg (fun after : NativeViewType n source P =>
    (pure ((installBeaconKernel owner shell kernel before.1.1.server.world.world).1,
      maskViewedSlot (source := source)
        (commitViewedNative (source := source) after (slotView direction position before))) :
      OracleComp ServiceSpec (Bool × SlotViewType n source P KemSK)))
    (nativeView_installed_refresh direction position before.1.1 owner shell kernel)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshPhaseView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshPhaseView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refresh_phase_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refresh_phase_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshOwnerView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshOwnerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refresh_owner_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refresh_owner_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshViewedServer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshViewedServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_refresh_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_refresh_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_install_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.physical_lineage_install_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erase_completed_install_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erase_completed_install_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_installed_refresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_installed_refresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInstallWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInstallWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_word_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInstallWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.refreshViewedServer,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedSlot]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_word_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nativeView_installed_refresh,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.install_word_run]

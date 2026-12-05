-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureCreate
/-! Actual Native callback assembly retains provider, saved reads and root cache. Generic postmap identities below are bookkeeping only; concrete Create and Bundle operations supply their own entering-view factorization internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot (Native State)

/-- Commit a complete reached Native view while retaining every other actual slot coordinate. -/
def commitViewedNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (after : NativeViewType n source P) (before : SlotViewType n source P KemSK) :
    SlotViewType n source P KemSK := ((after, before.1.2), before.2)

/-- A concrete current-Native update commutes with the full slot projection. -/
theorem slotView_native_update {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (after : Native n source P) :
    slotView direction position ((after, before.1.2), before.2) =
      commitViewedNative (source := source) (nativeView direction position after)
        (slotView direction position before) := rfl

/-- Native lifting rejoins the same original callback result and full projected Native state. -/
theorem native_work_map {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (direction : Direction) (position : Nat)
    (work : StateT (Native n source P)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork work).run before =
      (fun result => (result.1, commitViewedNative (source := source) result.2
        (slotView direction position before))) <$>
        (Prod.map id (nativeView direction position) <$> work.run before.1.1) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork,
    StateT.run, Functor.map_map]
  rfl

/-- The real Native getter returns and installs the same current masked Native view. -/
noncomputable def erasedGetNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) (NativeViewType n source P) :=
  fun before =>
    let current := maskViewedSlot (source := source) before
    pure (current.1.1, current)

/-- The actual getter preserves its mapped Native reply jointly with the complete projected reached state. -/
theorem get_native_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map (nativeView direction position) (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative (n := n) (source := source)
          (P := P) (KemSK := KemSK)).run before =
      (erasedGetNative (source := source)).run (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork, erasedGetNative, StateT.run, map_pure]
  rfl

/-- The canonical Native setter commits the supplied projected Native and applies the actual current mask. -/
noncomputable def erasedPutNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (after : NativeViewType n source P) : StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) Unit := fun before =>
  pure ((), maskViewedSlot (source := source) (commitViewedNative (source := source) after before))

/-- The actual setter preserves the original Unit reply and complete projected reached state. -/
theorem put_native_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (before : State n source P KemSK)
    (after : Native n source P) :
    Prod.map id (slotView direction position) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative (KemSK := KemSK) after).run before =
      (erasedPutNative (source := source) (nativeView direction position after)).run
        (slotView direction position before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork, erasedPutNative, StateT.run, map_pure]
  rfl

/-- The exact public Bundle phase gate and already supplied scalar choice. -/
def bundleChoice {source : RegistrationNativeMldsa.Source}
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    Option (Option PqxdhJointGapDh.ScalarBytes) :=
  match owner.phase with
  | .fresh => some none
  | .freshWithCoins scalar => some (some scalar)
  | _ => none

/-- The same Bundle choice uses only the retained projected phase. -/
def viewedBundleChoice {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (owner : OwnerViewType n source P) : Option (Option PqxdhJointGapDh.ScalarBytes) :=
  match owner.2.2.2.2.2.2.2.1 with
  | .inl (.fresh) => some none
  | .inl (.freshWithCoins scalar) => some (some scalar)
  | _ => none

/-- Bundle admission and its supplied scalar do not inspect an erased established application. -/
theorem bundle_choice_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    viewedBundleChoice (n := n) (source := source) (P := P)
        (beaconOwnerView direction position before owner) = bundleChoice owner := by
  cases maskEq : eraseCompletedFor direction position before owner <;> cases phaseEq : owner.phase <;>
    simp [viewedBundleChoice, bundleChoice, beaconOwnerView, beaconPhaseView, maskEq, phaseEq]

/-- In each actually admitted Bundle phase, the projected owner reconstructs the exact original owner. -/
theorem bundle_owner_admitted {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (direction : Direction) (position : Nat) (before : Native n source P)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (admitted : (bundleChoice owner).isSome = true) :
    disclosureOwner (n := n) (source := source) (P := P)
        (beaconOwnerView direction position before owner) = owner := by
  cases owner with
  | mk pin identitySeed prekeyScalar prekeyPublic kemHandle kemPublic worldOwner phase edHistory =>
    cases phase <;>
      simp_all [bundleChoice, disclosureOwner, beaconOwnerView, beaconPhaseView]

/-- The literal public Bundle program returns the actual absent-owner result without changing its owner state. -/
theorem bundle_program_absent {n : Nat} {source : RegistrationNativeMldsa.Source} {E KemSK I : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (absent : owners[index]? = none) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program
      (n := n) (source := source) (E := E) setup index).run owners =
      pure (.ok none, owners) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program
  rw [StateT.run_bind, StateT.run_get, pure_bind, absent, StateT.run_pure]

/-- Repeating the real current-only runtime mask preserves the same complete state. -/
theorem mask_current_idempotent {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : State n source P KemSK) :
    maskCurrentSlotState (maskCurrentSlotState before) = maskCurrentSlotState before := rfl

/-- The full actual Native getter run, including its returned Native value and complete reached slot state. -/
theorem get_native_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : State n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative (n := n) (source := source)
      (P := P) (KemSK := KemSK)).run before =
      pure (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative before.1.1,
        maskCurrentSlotState before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork, StateT.run, map_pure]
  rfl

/-- The full actual Native setter run retains the exact entering provider, saved reads and root cache. -/
theorem put_native_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : State n source P KemSK) (after : Native n source P) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative (KemSK := KemSK) after).run before =
      pure ((), ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative after, before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork, StateT.run, map_pure]

/-- The literal Bundle program preserves its full owner state when the actual phase gate refuses. -/
theorem bundle_program_refused {n : Nat} {source : RegistrationNativeMldsa.Source} {E KemSK I : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : owners[index]? = some owner) (refused : bundleChoice owner = none) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program
      (n := n) (source := source) (E := E) setup index).run owners =
      pure (.ok none, owners) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program
  rw [StateT.run_bind, StateT.run_get, pure_bind, found]
  dsimp only
  cases phaseEq : owner.phase <;> simp_all [bundleChoice, StateT.run_pure]


section Bundle
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E)
  (StateT P ProbComp))

/-- The actual complete Bundle callback returns its absent-owner answer and current-only mask. -/
theorem bundle_absent_run (index : Nat) (before : State n source P KemSK)
    (absent : before.1.1.beacons[index]? = none) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle
      setup checks representation created selected pairs publicKey challenge writer index).run before =
      pure (.ok none, maskCurrentSlotState before) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle
  rw [StateT.run_bind, get_native_run, pure_bind]
  dsimp only
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative]
  rw [bundle_program_absent setup index _ absent]
  simp only [simulateQ_pure, StateT.run_bind, StateT.run_pure, pure_bind,
    get_native_run, put_native_run]
  rfl

/-- Refusing the actual phase gate preserves the complete Bundle callback state except its real mask. -/
theorem bundle_refused_run (index : Nat) (before : State n source P KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : before.1.1.beacons[index]? = some owner) (refused : bundleChoice owner = none) :
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle
      setup checks representation created selected pairs publicKey challenge writer index).run before =
      pure (.ok none, maskCurrentSlotState before) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle
  rw [StateT.run_bind, get_native_run, pure_bind]
  dsimp only
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative]
  rw [bundle_program_refused setup index _ owner found refused]
  simp only [simulateQ_pure, StateT.run_bind, StateT.run_pure, pure_bind,
    get_native_run, put_native_run]
  rfl
end Bundle

#guard_full_output_values erasedGetNative includes [maskViewedSlot]
#guard_full_output_values erasedPutNative includes [commitViewedNative, maskViewedSlot]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.commitViewedNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.commitViewedNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_native_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView_native_update
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.native_work_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.native_work_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedGetNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedGetNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.get_native_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.get_native_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPutNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPutNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.put_native_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.put_native_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleChoice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleChoice
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedBundleChoice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.viewedBundleChoice
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_choice_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_choice_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_owner_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_owner_admitted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_absent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.mask_current_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.mask_current_idempotent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.get_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.get_native_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.put_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.put_native_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_absent_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_absent_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_refused_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_refused_run

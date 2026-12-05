-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBundleFrame

/-! The original Bundle wrapper executes its owner-only controller once between the actual current Native getter and reached-owner commit. The whole reply/full Word-platform view is derived internally from that same complete program and rejoin. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Literal original reached-owner commit, with both real current-only masks. -/
def finishBundleOwners (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative {maskNative before.1.1 with beacons := owners}, before.1.2), before.2)

/-- The kept owner commit retains the full reached server/platform, provider, snapshots and cache. -/
def finishViewedBundleOwners (owners : List (OwnerViewType n source P))
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let current := maskViewedSlot (source := source) before
  let native : NativeViewType n source P :=
    (current.1.1.1, owners, current.1.1.2.2.1, current.1.1.2.2.2.1, current.1.1.2.2.2.2)
  maskViewedSlot (source := source) (commitViewedNative (source := source) native current)

/-- Literal original Bundle getter/run/fresh-commit factorization, without a body or poststate premise. -/
theorem bundled_run {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (before : State n source P KemSK) :
    (BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before =
      (fun result => (result.1.1, finishBundleOwners result.1.2 result.2)) <$>
        (simulateQ (BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
          ((BeaconBundle.program (n := n) (source := source) (E := E) setup index).run (maskNative before.1.1).beacons)).run
            (maskCurrentSlotState before) := by
  simp only [BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run, put_native_run,
    pure_bind, map_pure, bind_pure_comp]
  rfl

/-- The actual reached owner commit is projected using its own reached physical table. -/
theorem bundled_rejoin_view (direction : Direction) (position : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK) :
    slotView direction position (finishBundleOwners owners before) =
      finishViewedBundleOwners (source := source) (projectedOwners direction position before.1.1 owners)
        (slotView direction position before) := rfl

/-- Rejoin the same projected returned owners and original reply over the complete reached kept Word state. -/
def bundleRejoinViewed
    (actual : (RustM (Option (alloc.vec.Vec U8)) × List (OwnerViewType n source P)) × SlotViewType n source P KemSK) :=
  (actual.1.1, finishViewedBundleOwners (source := source) actual.1.2 actual.2)

/-- The actual getter/mask executes before the original Bundle controller; returned owners commit only to its reached state. -/
noncomputable def erasedBundled {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RustM (Option (alloc.vec.Vec U8))) := fun before =>
  bundleRejoinViewed (source := source) <$>
    (erasedBundleExecution setup writer index before.1.1.2.1).run (maskViewedSlot (source := source) before)

/-- Complete original Bundle preserves its exact reply/full reached kept state for every initial view and arbitrary writer. -/
theorem bundled_view {E I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (direction : Direction) (position : Nat) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer index).run before =
      (erasedBundled (source := source) setup writer index).run (slotView direction position before) := by
  rw [bundled_run]
  have actual := bundle_program_run_view setup checks representation created selected pairs publicKey challenge writer
    index direction position (maskNative before.1.1).beacons (maskCurrentSlotState before)
  have mapped := congrArg (fun execution => bundleRejoinViewed (source := source) <$> execution) actual
  have rejoin : (fun actual :
      (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK =>
      Prod.map id (slotView direction position) (actual.1.1, finishBundleOwners actual.1.2 actual.2)) =
      bundleRejoinViewed (source := source) ∘ projectBundleProgram direction position := by
    funext result
    exact congrArg (fun state => (result.1.1, state)) (bundled_rejoin_view direction position result.1.2 result.2)
  simp only [Functor.map_map, rejoin] at mapped ⊢
  simp only [erasedBundled, StateT.run, slotView_mask_current] at mapped ⊢
  convert mapped using 1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishBundleOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishBundleOwners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedBundleOwners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedBundleOwners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_rejoin_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_rejoin_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleRejoinViewed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundleRejoinViewed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_program_run_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundled_rejoin_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBundleExecution,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedSlot,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedBundleOwners]

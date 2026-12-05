-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRootView

/-! The complete original driver retains the ordinary request journal, exact root interception and same saved-owner primitive program. Each query and complete program factors through the entering kept locals and Word without an incoming source or handler frame. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual ordinary driver records the same public request and then executes the original saved-owner primitive. -/
theorem finish_beacon_old_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) =
      (fun result => (((result.1, owners),
        {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
        (before.1, result.2))) <$>
        (simulateQ (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2 := by
  simp only [beaconOld, agreementJournal, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind]
  simp only [beaconBase, StateT.run]
  change (fun result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK) =>
      (((result.1, owners), {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), result.2)) <$>
    ((fun result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK =>
      (result.1, (before.1, result.2))) <$>
      (simulateQ (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2) = _
  rw [Functor.map_map]
  rfl

/-- Original ordinary agreement on the kept state, with its exact public request journal append. -/
noncomputable def erasedFinishBeaconOld {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    FinishViewM n source P KemSK (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query) :=
  fun owners environment before =>
    (fun result => (((result.1, owners),
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
      (before.1, result.2))) <$>
      (simulateQ (erasedFinishKernel setup selected pairs publicKey challenge exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2

/-- Every actual ordinary driver query keeps its original reply, grown journal and same complete reached kept state. -/
theorem finish_beacon_old_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (direction : Direction) (position : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) =
    ((((erasedFinishBeaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  let work := RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some owner.kemHandle) query
  let post := fun result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × SlotViewType n source P KemSK =>
    (((result.1, projectedOwners direction position before.2.1.1 owners),
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
      (before.1, result.2))
  have lifted := congrArg (fun actual => post <$> actual)
    (finish_kernel_program_view setup selected pairs publicKey challenge exposed owner oneTime direction position work before.2)
  calc
    _ = post <$> (Prod.map id (slotView direction position) <$>
        (simulateQ (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime) work).run before.2) := by
      rw [finish_beacon_old_run]
      simp only [Functor.map_map]
      rw [← bind_pure_comp, ← bind_pure_comp]
      apply bind_congr_of_forall_mem_support
      intro actual supported
      simp only [projectFinishLocals, post, finish_prod_map_eta, id_eq]
      rw [finish_kernel_program_owner_views setup selected pairs publicKey challenge exposed owner oneTime
        direction position owners work before.2 actual supported]
    _ = _ := lifted

/-- The actual root-versus-ordinary driver dispatch, preserving the original saved operands and root ordinal. -/
noncomputable def erasedFinishDriver {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (FinishViewM n source P KemSK)
  | .inl query => erasedFinishBeaconRoot setup.hmac rootIndex query
  | .inr query => erasedFinishBeaconOld setup selected pairs publicKey challenge exposed owner oneTime query

/-- Every original driver query factors through the entering kept locals with no source/handler-frame premise. -/
theorem finish_driver_query_view {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (direction : Direction) (position : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query).run owners).run environment).run before) =
    ((((erasedFinishDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  cases query with
  | inl query => exact finish_beacon_root_view direction position setup.hmac rootIndex query owners environment before
  | inr query => exact finish_beacon_old_view setup selected pairs publicKey challenge exposed owner oneTime direction position query owners environment before

/-- Every complete original driver program threads its same replies, reached journal, observations and full kept state. -/
theorem finish_driver_program_view {I A : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (direction : Direction) (position : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((simulateQ (beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run owners).run environment).run before) =
    ((((simulateQ (erasedFinishDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  revert owners environment before
  induction work using OracleComp.inductionOn with
  | pure value => intro owners environment before; rfl
  | query_bind query next ih =>
      intro owners environment before
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← finish_driver_query_view setup selected pairs publicKey challenge exposed owner oneTime rootIndex direction position query owners environment before]
      simp only [bind_map_left]
      apply bind_congr_of_forall_mem_support
      intro actual supported
      exact ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_old_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_old_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishBeaconOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishBeaconOld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_old_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_old_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishDriver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishDriver
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_query_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_program_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_old_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_kernel_program_owner_views]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_query_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_root_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_old_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_driver_query_view]

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsFinishOpening

/-! Literal application copying, one typed installation and phase/physical-abort continuations follow the actual opening result at its same complete reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual typed-install Bool selects local publication or the charged physical abort with no CTX query. -/
theorem finish_install_suffix_class (kind : QueryClass) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.installSuffix index owner completed copied installed).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  cases installed
  · exact finish_rejected_class kind owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before
  · simpa only [Component.BeaconFinish.installSuffix, Bool.true_eq, ite_true, StateT.run_map, isQueryBoundP_map_iff] using
      finish_phase_class kind index (.established ⟨completed.control, completed.binding, completed.application⟩) owners environment before

/-- Copy failures remain literal; a copied application enters one actual typed install and continues on its actual Bool. -/
theorem finish_install_continuation_class (kind : QueryClass) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.installContinuation index owner completed).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold Component.BeaconFinish.installContinuation
  cases CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok copied =>
    dsimp only
    exact triple_bind_class_bound (servicePredicate kind) _ _ 0 0
      (finish_install_class kind owner.worldOwner _ completed.kernel)
      (fun installed => finish_install_suffix_class kind index owner completed copied installed)
      owners environment before

/-- Every opening result follows the original abort or typed-install continuation at zero additional CTX cost. -/
theorem finish_after_opening_class (kind : QueryClass) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.afterOpening index owner opened).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  cases opened with
  | fail error => exact finish_rejected_class kind owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before
  | div => exact finish_rejected_class kind owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before
  | ok result => cases result with
    | Err aborted => exact finish_rejected_class kind owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before
    | Ok completed => exact finish_install_continuation_class kind index owner completed owners environment before

/-- The actual ready branch enters its first opening once; all ready/refusal outcomes retain the original changing state. -/
theorem finish_post_class (kind : QueryClass) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.post kdf index owner ready).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  cases ready with
  | fail error => exact (finish_rejected_class kind owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before).mono (Nat.zero_le _)
  | div => exact (finish_rejected_class kind owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before).mono (Nat.zero_le _)
  | ok result => cases result with
    | none => exact (finish_rejected_class kind owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before).mono (Nat.zero_le _)
    | some actual =>
      unfold Component.BeaconFinish.post
      dsimp only
      simpa only [Nat.add_zero] using triple_bind_class_bound (servicePredicate kind) _ _ (openingCost kind) 0
        (finish_initial_opening_class kind kdf actual)
        (fun opened => finish_after_opening_class kind index owner opened) owners environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_suffix_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_suffix_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_continuation_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_continuation_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_after_opening_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_after_opening_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_post_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_post_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_continuation_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_suffix_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_after_opening_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_rejected_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_install_continuation_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_post_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_initial_opening_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_after_opening_class]

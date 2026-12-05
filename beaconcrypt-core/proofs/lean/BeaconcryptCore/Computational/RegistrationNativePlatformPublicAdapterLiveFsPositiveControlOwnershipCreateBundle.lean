-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnershipHandlers
/-! Actual Create and Bundle retain all Server frontend fields through their original adaptive local programs and fresh reached-state commits. Every query-frame obligation is supplied internally by the actual trusted or writer handler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- A local frontend program commits its returned owners and environment onto the actual reached image. -/
theorem beacon_program_image {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      frontendImage actual.2 = frontendImage before)
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT EnvH (OracleComp spec)) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((beaconWorkH
      (RegistrationNativePlatformGenericBundle.evaluate impl work)).run before)) :
    frontendImage result.2 = frontendImage before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run] at supported
  obtain ⟨actual, member, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (image_rejoin actual.1.1.2 actual.1.2 actual.2).trans
    ((simulate_image impl frame _ _ actual member).trans (image_mask before))

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Actual Create preserves all Server frontend fields for every supported complete outcome, with no caller frame certificate. -/
theorem create_image (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support
      ((createH setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before)) :
    frontendImage result.2 = frontendImage before :=
  beacon_program_image _
    (trusted_create_image setup checks representation created selected pairs publicKey challenge)
    (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId) before result supported

/-- Actual Bundle preserves the complete Server frontend through all dynamic writer and trusted outcomes. -/
theorem bundle_image
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (before : StateH n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support
      ((bundleH setup checks representation created selected pairs publicKey challenge writer index).run before)) :
    frontendImage result.2 = frontendImage before :=
  beacon_program_image _
    (bundle_handler_image setup checks representation created selected pairs publicKey challenge writer)
    (RegistrationNativePlatformGenericBundle.program E setup source index) before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_program_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_program_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_image

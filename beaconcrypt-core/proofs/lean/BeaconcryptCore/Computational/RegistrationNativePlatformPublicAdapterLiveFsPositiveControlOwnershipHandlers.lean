-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnership
/-! The original private KEM, trusted constructor and Bundle writer handlers preserve the entire Server frontend image. Each local condition is discharged from the actual callback body, retaining every reached provider, World, platform and root state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Every actual private KEM route retains the full frontend while keeping its actual provider poststate. -/
theorem kem_image (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((kemProviderH setup selected pairs publicKey challenge exposed query).run before)) :
    frontendImage result.2 = frontendImage before := by
  unfold kemProviderH at supported
  split at supported
  · split at supported <;> exact provider_image _ before result supported
  · exact provider_image _ before result supported

/-- Every actual trusted constructor branch preserves the full pin, consumed-ID, control and session image internally. -/
theorem trusted_create_image (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support
      ((trustedCreateH setup checks representation created selected pairs publicKey challenge query).run before)) :
    frontendImage result.2 = frontendImage before := by
  rcases query with request | request | request | request
  · exact finish_native_image _ before result (fun actual member => world_image _ before actual member) supported
  · exact primitive_image setup checks representation created.seed request before result supported
  · cases request with
    | create => exact kem_image setup selected pairs publicKey challenge false (.inr (.inl .create)) before result supported
    | reveal handle => exact kem_image setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) before result supported
    | decapsulate key ciphertext =>
      exact congrArg (fun point => frontendImage point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  · exact congrArg (fun point => frontendImage point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The actual Bundle handler frames the full frontend through both trusted and stateful writer callbacks. -/
theorem bundle_handler_image
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support
      ((bundleHandlerH setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    frontendImage result.2 = frontendImage before := by
  cases query with
  | inl request => exact trusted_create_image setup checks representation created selected pairs publicKey challenge request before result supported
  | inr request => exact platform_image (writer request) before result supported

/-- The existing query-step invariant theorem lifts local image frames through any unchanged adaptive frontend program. -/
theorem simulate_image {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      frontendImage actual.2 = frontendImage before)
    (work : OracleComp spec Value) (before : StateH n source P KemSK)
    (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    frontendImage result.2 = frontendImage before :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun state => frontendImage state = frontendImage before)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_image

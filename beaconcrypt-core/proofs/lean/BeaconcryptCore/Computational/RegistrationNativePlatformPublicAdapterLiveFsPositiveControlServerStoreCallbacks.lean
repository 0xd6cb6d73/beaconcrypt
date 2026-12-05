-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlServerStoreFrames
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyBundle
/-! The actual Create and Bundle callbacks preserve the complete Server store through their genuine non-install source syntax. Provider, primitive, writer, owner and environment effects remain in the complete reached H state. Local syntax certificates are discharged by the original public source-program theorems. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- Every actual private KEM route retains the complete Server store and its genuine provider effects. -/
theorem kem_server_store (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support
      ((kemProviderH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  unfold kemProviderH at supported
  split at supported
  · split at supported <;> exact provider_server_store _ before result supported
  · exact provider_server_store _ before result supported

/-- Every original non-install trusted callback preserves the full store with its actual provider and native effects. -/
theorem trusted_create_server_store
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (safe : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancy.Safe query)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge query).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  rcases query with request | request | request | request
  · exact finish_native_server_store _ before result
      (fun actual member => world_server_store _ before actual
        (fun reached called => effects_server_store request (by cases request <;> exact safe)
          before.1.1.server.world.world reached called) member) supported
  · exact primitive_server_store cfg.setup cfg.checks cfg.representation cfg.created.seed request before result supported
  · cases request with
    | create => exact kem_server_store cfg false (.inr (.inl .create)) before result supported
    | reveal handle => exact kem_server_store cfg false (.inr (.inl (.reveal handle))) before result supported
    | decapsulate key ciphertext =>
        exact congrArg (fun point => serverStoreH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  · exact congrArg (fun point => serverStoreH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- Actual Bundle writer and trusted branches preserve the full store under their original internal non-install scope. -/
theorem bundle_handler_server_store
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyBundle.Allowed query)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer query).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  cases query with
  | inl request => exact trusted_create_server_store cfg request allowed before result supported
  | inr request => exact platform_server_store (cfg.writer request) before result supported

/-- Complete actual Create internally supplies its genuine non-install certificate and retains the whole reached Server store. -/
theorem create_server_store (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((createH cfg.setup cfg.checks cfg.representation cfg.created
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  beacon_work_server_store
    (RegistrationNativePlatformGenericBundle.liftLegacy
      (trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge)
      (RegistrationNativeBeaconFrontend.create cfg.setup source edPin mlPin keyId)) before result
    (fun actual member =>
      (simulate_server_store _ _ (trusted_create_server_store cfg) _
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancy.create_work
          cfg.setup edPin mlPin keyId _ _)
        ((maskNativeH before.1.1, before.1.2), before.2) actual member).trans
          (server_store_mask before)) supported

/-- Complete actual Bundle internally supplies its dynamic non-install certificate, preserving writer failures and the reached store. -/
theorem bundle_server_store (owner : Nat) (before : StateH n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source P KemSK)
    (supported : result ∈ support ((bundleH cfg.setup cfg.checks cfg.representation cfg.created
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  beacon_work_server_store
    (RegistrationNativePlatformGenericBundle.evaluate
      (bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge cfg.writer)
      (RegistrationNativePlatformGenericBundle.program E cfg.setup source owner)) before result
    (fun actual member =>
      (simulate_server_store _ _ (bundle_handler_server_store cfg) _
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyBundle.program_work
          cfg.setup owner _ _)
        ((maskNativeH before.1.1, before.1.2), before.2) actual member).trans
          (server_store_mask before)) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_server_store

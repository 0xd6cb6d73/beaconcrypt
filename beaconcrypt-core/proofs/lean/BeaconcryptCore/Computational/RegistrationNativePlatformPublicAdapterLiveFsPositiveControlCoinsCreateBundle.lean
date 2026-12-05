-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsNative
/-! Actual Create and Bundle interpret their unchanged frontend programs through internally certified coin-only leaves. Constructor, private-provider, writer, failure and fresh-current commit behavior remain part of the complete returned state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhKemIndCca
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Every actual trusted constructor leaf is internally coin-only, including excluded KEM branches. -/
theorem trusted_create_only (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((trustedCreateH setup checks representation created selected pairs publicKey challenge query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .inl _ => finish_native_only _ (world_only _ (effects_only _)) state
    | .inr (.inl request) => primitive_other_only setup checks representation created.seed request state
    | .inr (.inr (.inl .create)) => kem_only setup selected pairs publicKey challenge false (.inr (.inl .create)) state
    | .inr (.inr (.inl (.reveal handle))) => kem_only setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) state
    | .inr (.inr (.inl (.decapsulate _ _))) => allQueriesSatisfy_pure _ _
    | .inr (.inr (.inr _)) => allQueriesSatisfy_pure _ _

/-- The full literal Create AST and its actual reached-state commit are internally coin-only. -/
theorem create_only (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (state : StateH n source P KemSK) :
    ((createH setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run state).AllQueriesSatisfy OnlyCoins :=
  beacon_lens_only _ (fun _ _ => onlyCoins_simulate_run _
    (trusted_create_only setup checks representation created selected pairs publicKey challenge) _) state

/-- The actual Bundle handler keeps both trusted callbacks and the configured writer's reached effects. -/
theorem bundle_handler_only
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) (state : StateH n source P KemSK) :
    ((bundleHandlerH setup checks representation created selected pairs publicKey challenge writer query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .inl request => trusted_create_only setup checks representation created selected pairs publicKey challenge request state
    | .inr request => platform_only (writer request) state

/-- The full literal Bundle AST retains every dynamic callback and its actual local-state commit. -/
theorem bundle_only
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) (state : StateH n source P KemSK) :
    ((bundleH setup checks representation created selected pairs publicKey challenge writer index).run state).AllQueriesSatisfy OnlyCoins :=
  beacon_lens_only _ (fun _ _ => onlyCoins_simulate_run _
    (bundle_handler_only setup checks representation created selected pairs publicKey challenge writer) _) state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.trusted_create_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.create_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_handler_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_only

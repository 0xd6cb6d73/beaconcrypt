-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformGenericBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle
/-! Actual Create and Bundle execute their original extracted controllers on local Beacon owners and environment until the reached-state commit. World effects, private KEM creation and the configured stateful writer retain their source order; existing literal certificates exclude secret-valued KEM leaves in these callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open PqxdhKemIndCca
section CreateBundle
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

private def zeroSecretH : MlKemSharedSecret := List.Vector.replicate 32 0
private def zeroCiphertextH : MlKem768Ciphertext := List.Vector.replicate 1088 0

/-- Concrete trusted leaves for the literal Create/Bundle controllers. Secret-valued KEM branches are excluded by their existing internal source certificates. -/
noncomputable def trustedCreateH : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK)
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => finishNativeH (worldWorkH (effectsH query))
  | .inr (.inl query) => primitiveOtherH setup checks representation created.seed query
  | .inr (.inr (.inl .create)) => kemProviderH setup selected pairs publicKey challenge false (.inr (.inl .create))
  | .inr (.inr (.inl (.reveal handle))) => kemQueryH setup selected pairs publicKey challenge handle
  | .inr (.inr (.inl (.decapsulate _ _))) => pure none
  | .inr (.inr (.inr _)) => pure (zeroCiphertextH, zeroSecretH)

/-- Constructor phases and owner allocation use the literal original Create controller and commit onto the state reached by its leaves. -/
noncomputable def createH (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Nat)) :=
  beaconWorkH (RegistrationNativePlatformGenericBundle.liftLegacy
    (trustedCreateH setup checks representation created selected pairs publicKey challenge)
    (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId))

/-- Bundle uses the configured stateful writer on the reached platform, preserving its failures and effects. -/
noncomputable def bundleHandlerH
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK)
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => trustedCreateH setup checks representation created selected pairs publicKey challenge query
  | .inr query => platformWorkH (writer query)

/-- Pure Ed signing history, one-time sampling, extracted encoding and final phase changes follow the original Bundle AST and local-state commit. -/
noncomputable def bundleH
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (index : Nat) : HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (Option (alloc.vec.Vec U8))) :=
  beaconWorkH (RegistrationNativePlatformGenericBundle.evaluate
    (bundleHandlerH setup checks representation created selected pairs publicKey challenge writer)
    (RegistrationNativePlatformGenericBundle.program E setup source index))

/-- Every branch of the exact constructor AST excludes secret-valued KEM queries internally. -/
theorem createScopeH (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.Quiet
      (RegistrationNativeBeaconFrontend.create (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        setup source edPin mlPin keyId) :=
  RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.create_literal setup edPin mlPin keyId

/-- Every dynamic Bundle path retains its original internal World-and-writer scope certificate. -/
theorem bundleScopeH (index : Nat) :
    RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Safe
      (RegistrationNativePlatformGenericBundle.program (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        E setup source index) :=
  RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe setup index

end CreateBundle
#guard_full_output_values createH includes [RegistrationNativeBeaconFrontend.create, beaconWorkH]
#guard_full_output_values bundleH includes [RegistrationNativePlatformGenericBundle.program,
  RegistrationNativeBeaconFrontend.outgoing, platformWorkH, beaconWorkH]
#guard_full_output_values createScopeH includes [
  RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.create_literal]
#guard_full_output_values bundleScopeH includes [
  RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createScopeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createScopeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleScopeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleScopeH

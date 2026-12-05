-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordKem
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordEffects
import BeaconcryptCore.Computational.RegistrationNativeKemBackend
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly
/-! The live native leaves reuse the actual classical role backend and authentication controller. Only World storage carries opaque chains; conversion, DH, verification operands, root traces, private provider state and native uniform-mask boundaries keep their source behavior. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section NativeLeaves
variable {n : Nat} {I KemSK P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The original native boundary masks only the uniform accounting coordinate after its full callback. -/
noncomputable def finishNativeH
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := fun before =>
  (fun result => (result.1, ((maskNativeH result.2.1.1, result.2.1.2), result.2.2))) <$> work.run before

/-- Classical conversions, generated scalars and DH use the original Server role backend, separately from the private KEM provider. -/
noncomputable def primitiveOtherH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) :
    QueryImpl RegistrationNativeKemInterface.OtherSpec
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun query =>
  finishNativeH (nativeWorkH fun before =>
    (fun result => (result.1, { before with server := { before.server with
      world := { before.server.world with auxiliary := result.2 } } })) <$>
      simulateQ coins ((RegistrationNativeKemBackend.serverOther setup checks representation seed query).run
        before.server.world.auxiliary))

/-- The unchanged authentication controller forwards its hash to the actual shared World cache and uses every original verification operand. -/
noncomputable def authenticationCallbacksH (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) :
    QueryImpl RegistrationAuthenticationExecutor.Spec
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .hash request => do
      let digest ← worldWorkH (effectsH (.inr (.hash
        (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))))
      pure (.Some (RegistrationAuthenticationShared.digestArray digest))
  | .mldsa request => pure (RegistrationAuthenticationShared.verifyMldsa verify request)
  | .ed25519 request => pure (RegistrationAuthenticationShared.verifyEd25519 crypto request)

/-- Actual pin-bound authentication keeps its original events and all Rust outcomes, applying only the original final native accounting mask. -/
noncomputable def authenticateH (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication)) :=
  finishNativeH (simulateQ (authenticationCallbacksH crypto verify)
    (RegistrationAuthenticationExecutor.begin pin packet))

/-- Replay-aware one-use retention executes the actual root-free store and commits only its frontend fields. -/
noncomputable def retainReferenceH
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Nat)) :=
  frontendWorkH fun before => StateT.lift (simulateQ coins
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before))

end NativeLeaves
#guard_full_output_values primitiveOtherH includes [RegistrationNativeKemBackend.serverOther]
#guard_full_output_values primitiveOtherH excludes [kemProviderH]
#guard_full_output_values authenticateH includes [RegistrationAuthenticationExecutor.begin, effectsH]
#guard_full_output_values retainReferenceH includes [
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, frontendWorkH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveOtherH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveOtherH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticationCallbacksH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticationCallbacksH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticateH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticateH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.retainReferenceH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.retainReferenceH

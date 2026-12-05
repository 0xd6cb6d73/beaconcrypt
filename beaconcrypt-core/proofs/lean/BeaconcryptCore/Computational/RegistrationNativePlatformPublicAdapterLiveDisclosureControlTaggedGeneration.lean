-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration
/-! Concrete key-generation contracts for the actual control source. Each generated private object retains its original native sample, the public view is derived from the same source, and all caller RNG replies remain joint. The selected profile uses native ideal sampling and does not claim to cover arbitrary deterministic caller generators. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (keyPair)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration (public_key kem)
open AdapterPublicWrapperRustT (RustT)
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator)
attribute [local instance] material platform allocator ed originalGenerators
variable (sharedTag : RootOutput) (hmac : HmacSha512)

noncomputable def prekey : AdapterBeaconConstructorGeneration.KxContract (crypto := originalCrypto sharedTag hmac) generator view
    (fun scalar => PqxdhRootTableInitialization.rootArray
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).dh.publicKey scalar))
    PqxdhJointGapDh.sampleScalar := by
  letI := originalCrypto sharedTag hmac
  exact {
  joint rng := (fun scalar => (scalar, rng)) <$> PqxdhJointGapDh.sampleScalar
  nativeMarginal _ := by simp only [Functor.map_map, id_map']
  realize := keyPair
  privateView _ := rfl
  publicView scalar := public_key hmac scalar
  operation _ := by simp only [Functor.map_map]; rfl

  }

noncomputable def ephemeral : AdapterPublicAgreementGeneration.Contract (crypto := originalCrypto sharedTag hmac) generator view
    (fun scalar => PqxdhRootTableInitialization.rootArray
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).dh.publicKey scalar))
    PqxdhJointGapDh.sampleScalar := by
  letI := originalCrypto sharedTag hmac
  exact {
    realize scalar rng := (keyPair scalar, rng)
    privateView _ _ := rfl
    publicView scalar _ := public_key hmac scalar
    operation _ := rfl
  }

theorem kemGeneration : RegistrationNativePlatformPublicAdapterCreateKem.Contract view
    (setup sharedTag hmac) kem generator where
  operation _ := by
    simp only [setup, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem,
      simulateQ_pure, map_pure, RustT.lift_pure]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration.prekey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration.prekey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration.ephemeral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration.ephemeral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration.kemGeneration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration.kemGeneration

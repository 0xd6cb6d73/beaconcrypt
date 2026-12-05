-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
/-! Concrete key-generation contracts for the actual control source. Each generated private object retains its original native sample, the public view is derived from the same source, and all caller RNG replies remain joint. The selected profile uses native ideal sampling and does not claim to cover arbitrary deterministic caller generators. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open AdapterPublicWrapperRustT (RustT)
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator)
attribute [local instance] material platform allocator ed originalGenerators
variable (hmac : HmacSha512)

/-- The Server retains its mandatory ML signing credential; Beacon creation does not consume this contract. -/
noncomputable def ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source) where
  joint rng := pure (some credential, rng)
  nativeMarginal _ := by rw [map_pure]; rfl
  realize := id
  privateView _ := rfl
  operation _ := by rw [map_pure, RustT.lift_pure]; rfl

noncomputable def identity : AdapterBeaconConstructorGeneration.EdContract generator view
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.joint hmac) PqxdhJointIdentity.sampleSeed where
  joint rng := (fun seed => (seed, rng)) <$> PqxdhJointIdentity.sampleSeed
  nativeMarginal _ := by simp only [Functor.map_map, id_map']
  realize := signingPair
  privateView _ := rfl
  publicView _ := rfl
  operation _ := by simp only [Functor.map_map]; rfl

/-- Literal generated public bytes agree with the source scalar interface after exact fixed-width normalization. -/
theorem public_key (scalar : PqxdhJointGapDh.ScalarBytes) :
    view.kxPublic (keyPair scalar).public_key = PqxdhRootTableInitialization.rootArray
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).dh.publicKey scalar) := by
  apply congrArg PqxdhRootTableInitialization.rootArray
  apply List.Vector.toList_injective
  change (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord scalar).toList =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord (PqxdhServerAuthWitnessDh.normalize scalar.toList)).toList
  rw [PqxdhServerAuthWitnessDh.normalize_word]

noncomputable def prekey : AdapterBeaconConstructorGeneration.KxContract (crypto := originalCrypto hmac) generator view
    (fun scalar => PqxdhRootTableInitialization.rootArray
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).dh.publicKey scalar))
    PqxdhJointGapDh.sampleScalar := by
  letI := originalCrypto hmac
  exact {
  joint rng := (fun scalar => (scalar, rng)) <$> PqxdhJointGapDh.sampleScalar
  nativeMarginal _ := by simp only [Functor.map_map, id_map']
  realize := keyPair
  privateView _ := rfl
  publicView scalar := public_key hmac scalar
  operation _ := by simp only [Functor.map_map]; rfl

  }

noncomputable def ephemeral : AdapterPublicAgreementGeneration.Contract (crypto := originalCrypto hmac) generator view
    (fun scalar => PqxdhRootTableInitialization.rootArray
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).dh.publicKey scalar))
    PqxdhJointGapDh.sampleScalar := by
  letI := originalCrypto hmac
  exact {
    realize scalar rng := (keyPair scalar, rng)
    privateView _ _ := rfl
    publicView scalar _ := public_key hmac scalar
    operation _ := rfl
  }

noncomputable def kem : AdapterBeaconConstructorKem.Representation view Unit where
  realize publicKey secret rng := (⟨publicKey, secret⟩, rng)
  publicView _ _ _ := rfl
  privateView _ _ _ := rfl

theorem kemGeneration : RegistrationNativePlatformPublicAdapterCreateKem.Contract view
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac) kem generator where
  operation _ := by
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup,
      PqxdhHypothesisWitness.toyKem, simulateQ_pure, map_pure, RustT.lift_pure]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.identity
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.prekey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.prekey
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ephemeral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ephemeral
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.kem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.kemGeneration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.kemGeneration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.public_key

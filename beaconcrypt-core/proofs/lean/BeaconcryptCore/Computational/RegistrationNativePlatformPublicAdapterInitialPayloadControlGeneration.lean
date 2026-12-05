-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
/-! Concrete key-generation contracts for the actual control source. Each generated private object retains its original native sample, the public view is derived from the same source, and all caller RNG replies remain joint. The selected profile uses native ideal sampling and does not claim to cover arbitrary deterministic caller generators. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open AdapterPublicWrapperRustT (RustT)
attribute [local instance] material platform allocator ed originalCrypto originalGenerators

/-- The Server retains its mandatory ML signing credential; Beacon creation does not consume this contract. -/
noncomputable def ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source) where
  joint rng := pure (some credential, rng)
  nativeMarginal _ := by rw [map_pure]; rfl
  realize := id
  privateView _ := rfl
  operation _ := by rw [map_pure, RustT.lift_pure]; rfl

noncomputable def identity : AdapterBeaconConstructorGeneration.EdContract generator view
    PqxdhServerAuthControlWitness.wJoint PqxdhJointIdentity.sampleSeed where
  joint rng := (fun seed => (seed, rng)) <$> PqxdhJointIdentity.sampleSeed
  nativeMarginal _ := by simp only [Functor.map_map, id_map']
  realize := signingPair
  privateView _ := rfl
  publicView _ := rfl
  operation _ := by simp only [Functor.map_map]; rfl

noncomputable def prekey : AdapterBeaconConstructorGeneration.KxContract generator view
    (fun scalar => PqxdhRootTableInitialization.rootArray
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup.dh.publicKey scalar))
    PqxdhJointGapDh.sampleScalar where
  joint rng := (fun scalar => (scalar, rng)) <$> PqxdhJointGapDh.sampleScalar
  nativeMarginal _ := by simp only [Functor.map_map, id_map']
  realize := keyPair
  privateView _ := rfl
  publicView _ := rfl
  operation _ := by simp only [Functor.map_map]; rfl

noncomputable def ephemeral : AdapterPublicAgreementGeneration.Contract generator view
    (fun scalar => PqxdhRootTableInitialization.rootArray
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup.dh.publicKey scalar))
    PqxdhJointGapDh.sampleScalar where
  realize scalar rng := (keyPair scalar, rng)
  privateView _ _ := rfl
  publicView _ _ := rfl
  operation _ := rfl

noncomputable def kem : AdapterBeaconConstructorKem.Representation view Unit where
  realize publicKey secret rng := (⟨publicKey, secret⟩, rng)
  publicView _ _ _ := rfl
  privateView _ _ _ := rfl

theorem kemGeneration : RegistrationNativePlatformPublicAdapterCreateKem.Contract view
    RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup kem generator where
  operation _ := by
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup,
      PqxdhHypothesisWitness.toyKem, simulateQ_pure, map_pure, RustT.lift_pure]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.ml' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.ml

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.prekey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.prekey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.ephemeral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.ephemeral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.kem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.kemGeneration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.kemGeneration

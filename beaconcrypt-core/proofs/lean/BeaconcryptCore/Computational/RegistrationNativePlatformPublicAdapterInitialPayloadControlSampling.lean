-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
/-! Concrete original monadic primitive methods preserve the caller RNG jointly with each sampled private key. Generation uses the same pinned source uniform oracle. Collection and persistent-local methods lift the literal complete source dictionaries without replacing a callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open AdapterPublicWrapperRustT (RustT)
attribute [local instance] material platform allocator ed cryptography sealing localOperations
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup

@[instance_reducible] noncomputable def originalCrypto : AdapterPublicWrapperRequestMonad.CryptoOperations (RustT ProbComp) where
  kxSecretBytes key := ⟨pure (cryptography.kxSecretBytes key)⟩
  convertPublic key := ⟨pure (cryptography.convertPublic key)⟩
  convertSecret key := ⟨pure (cryptography.convertSecret key)⟩
  scalarMult secret key := ⟨pure (cryptography.scalarMult secret key)⟩
  kemPublicFromBytes input := ⟨pure (cryptography.kemPublicFromBytes input)⟩
  kemCipherFromBytes input := ⟨pure (cryptography.kemCipherFromBytes input)⟩
  kemCipherBytes input := ⟨pure (cryptography.kemCipherBytes input)⟩
  kemSharedBytes input := ⟨pure (cryptography.kemSharedBytes input)⟩
  encapsulate rng key before := ⟨pure (cryptography.encapsulate rng key before)⟩
  decapsulate input secret := ⟨pure (cryptography.decapsulate input secret)⟩
  extract salt input := ⟨pure (cryptography.extract salt input)⟩
  expand width info prk := ⟨pure (cryptography.expand width info prk)⟩
  edPublicBytes key := ⟨pure (cryptography.edPublicBytes key)⟩
  edSign input secret := ⟨pure (cryptography.edSign input secret)⟩
  kxPublicBytes key := ⟨pure (cryptography.kxPublicBytes key)⟩
  kemPublicBytes key := ⟨pure (cryptography.kemPublicBytes key)⟩
  kxGenerate _ rng := RustT.lift ((fun scalar => (.Ok (keyPair scalar), rng)) <$> PqxdhJointGapDh.sampleScalar)

@[instance_reducible] noncomputable def originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp) where
  mldsaGenerate _ rng := pure (.Ok credential, rng)
  edGenerate _ rng := RustT.lift ((fun seed => (.Ok (signingPair seed), rng)) <$> PqxdhJointIdentity.sampleSeed)
  kemGenerate _ rng := pure (.Ok kemPair, rng)

@[instance_reducible] noncomputable def originalLocal : AdapterPublicWrapperRequestMonad.LocalOperations (RustT (StateT Unit ProbComp)) where
  auth_MldsaIdentity_public_key identity := ⟨pure (localOperations.auth_MldsaIdentity_public_key identity)⟩
  auth_MldsaIdentity_sign_requested identity request := ⟨pure (localOperations.auth_MldsaIdentity_sign_requested identity request)⟩
  ratchet_initial_ratchet_hkdf request := ⟨pure (localOperations.ratchet_initial_ratchet_hkdf request)⟩
  collections_KeyedHasher_Insts_CoreHashBuildHasherSipHasher13_build_hasher value := ⟨pure (localOperations.collections_KeyedHasher_Insts_CoreHashBuildHasherSipHasher13_build_hasher value)⟩
  ratchet_execute_seal_request request := ⟨pure (localOperations.ratchet_execute_seal_request request)⟩
  ratchet_execute_write_request request := ⟨pure (localOperations.ratchet_execute_write_request request)⟩

@[instance_reducible] noncomputable def originalContainers : AdapterPublicWrapperRequestMonad.ContainerOperations (RustT (StateT Unit ProbComp)) where
  setContains eq hash build alloc queryHash equivalent before query := ⟨pure (RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers.setContains eq hash build alloc queryHash equivalent before query)⟩
  setReserve eq hash build alloc before width := ⟨pure (RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers.setReserve eq hash build alloc before width)⟩
  setInsert eq hash build alloc before key := ⟨pure (RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers.setInsert eq hash build alloc before key)⟩
  mapContains eq hash build alloc queryHash equivalent before query := ⟨pure (RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers.mapContains eq hash build alloc queryHash equivalent before query)⟩
  mapReserve eq hash build alloc before width := ⟨pure (RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers.mapReserve eq hash build alloc before width)⟩
  mapEntry eq hash build alloc before key := ⟨pure (RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers.mapEntry eq hash build alloc before key)⟩
  vacantInsert alloc hash build before value := ⟨pure (RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers.vacantInsert alloc hash build before value)⟩

/-- The original source generator retains the exact sampled private scalar and returned RNG. -/
theorem scalar_generation (rng : Unit) :
    originalCrypto.kxGenerate generator rng = RustT.lift
      ((fun scalar => (.Ok (keyPair scalar), rng)) <$> PqxdhJointGapDh.sampleScalar) := rfl

/-- The original source identity generator retains the exact sampled private identity seed. -/
theorem identity_generation (rng : Unit) :
    originalGenerators.edGenerate generator rng = RustT.lift
      ((fun seed => (.Ok (signingPair seed), rng)) <$> PqxdhJointIdentity.sampleSeed) := rfl

/-- Source ML generation keeps the actual owned credential and caller RNG. -/
theorem ml_generation (rng : Unit) : originalGenerators.mldsaGenerate generator rng = pure (.Ok credential, rng) := rfl

/-- The persistent source's initial-ratchet KDF uses the same functional source output. -/
theorem initial (request : ratchet.InitialRatchetKdfRequest) :
    (originalLocal.ratchet_initial_ratchet_hkdf request).run = pure (.ok
      (RawCtxSourceHkdf.initialResponse RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto request).bytes) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.scalar_generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.scalar_generation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.identity_generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.identity_generation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.ml_generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.ml_generation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.initial

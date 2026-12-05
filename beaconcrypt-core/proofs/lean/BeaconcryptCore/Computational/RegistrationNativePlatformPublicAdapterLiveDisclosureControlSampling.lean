-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
/-! Concrete original monadic primitive methods preserve the caller RNG jointly with each sampled private key. Generation uses the same pinned source uniform oracle. Collection and persistent-local methods lift the literal complete source dictionaries without replacing a callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open AdapterPublicWrapperRustT (RustT)
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing kemPair)
attribute [local instance] material platform allocator ed sealing
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup

@[instance_reducible] noncomputable def originalCrypto (hmac : HmacSha512) : AdapterPublicWrapperRequestMonad.CryptoOperations (RustT ProbComp) where
  kxSecretBytes key := ⟨pure ((cryptography hmac).kxSecretBytes key)⟩
  convertPublic key := ⟨pure ((cryptography hmac).convertPublic key)⟩
  convertSecret key := ⟨pure ((cryptography hmac).convertSecret key)⟩
  scalarMult secret key := ⟨pure ((cryptography hmac).scalarMult secret key)⟩
  kemPublicFromBytes input := ⟨pure ((cryptography hmac).kemPublicFromBytes input)⟩
  kemCipherFromBytes input := ⟨pure ((cryptography hmac).kemCipherFromBytes input)⟩
  kemCipherBytes input := ⟨pure ((cryptography hmac).kemCipherBytes input)⟩
  kemSharedBytes input := ⟨pure ((cryptography hmac).kemSharedBytes input)⟩
  encapsulate rng key before := ⟨pure ((cryptography hmac).encapsulate rng key before)⟩
  decapsulate input secret := ⟨pure ((cryptography hmac).decapsulate input secret)⟩
  extract salt input := ⟨pure ((cryptography hmac).extract salt input)⟩
  expand width info prk := ⟨pure ((cryptography hmac).expand width info prk)⟩
  edPublicBytes key := ⟨pure ((cryptography hmac).edPublicBytes key)⟩
  edSign input secret := ⟨pure ((cryptography hmac).edSign input secret)⟩
  kxPublicBytes key := ⟨pure ((cryptography hmac).kxPublicBytes key)⟩
  kemPublicBytes key := ⟨pure ((cryptography hmac).kemPublicBytes key)⟩
  kxGenerate _ rng := RustT.lift ((fun scalar => (.Ok (keyPair scalar), rng)) <$> PqxdhJointGapDh.sampleScalar)

@[instance_reducible] noncomputable def originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp) where
  mldsaGenerate _ rng := pure (.Ok credential, rng)
  edGenerate _ rng := RustT.lift ((fun seed => (.Ok (signingPair seed), rng)) <$> PqxdhJointIdentity.sampleSeed)
  kemGenerate _ rng := pure (.Ok kemPair, rng)

@[instance_reducible] noncomputable def originalLocal (hmac : HmacSha512) : AdapterPublicWrapperRequestMonad.LocalOperations (RustT (StateT Unit ProbComp)) where
  auth_MldsaIdentity_public_key identity := ⟨pure ((localOperations hmac).auth_MldsaIdentity_public_key identity)⟩
  auth_MldsaIdentity_sign_requested identity request := ⟨pure ((localOperations hmac).auth_MldsaIdentity_sign_requested identity request)⟩
  ratchet_initial_ratchet_hkdf request := ⟨pure ((localOperations hmac).ratchet_initial_ratchet_hkdf request)⟩
  collections_KeyedHasher_Insts_CoreHashBuildHasherSipHasher13_build_hasher value := ⟨pure ((localOperations hmac).collections_KeyedHasher_Insts_CoreHashBuildHasherSipHasher13_build_hasher value)⟩
  ratchet_execute_seal_request request := ⟨pure ((localOperations hmac).ratchet_execute_seal_request request)⟩
  ratchet_execute_write_request request := ⟨pure ((localOperations hmac).ratchet_execute_write_request request)⟩

/-- The original source generator retains the exact sampled private scalar and returned RNG. -/
theorem scalar_generation (hmac : HmacSha512) (rng : Unit) :
    (originalCrypto hmac).kxGenerate generator rng = RustT.lift
      ((fun scalar => (.Ok (keyPair scalar), rng)) <$> PqxdhJointGapDh.sampleScalar) := rfl

/-- The original source identity generator retains the exact sampled private identity seed. -/
theorem identity_generation (rng : Unit) :
    originalGenerators.edGenerate generator rng = RustT.lift
      ((fun seed => (.Ok (signingPair seed), rng)) <$> PqxdhJointIdentity.sampleSeed) := rfl

/-- Source ML generation keeps the actual owned credential and caller RNG. -/
theorem ml_generation (rng : Unit) : originalGenerators.mldsaGenerate generator rng = pure (.Ok credential, rng) := rfl

/-- The persistent source's initial-ratchet KDF uses the same functional source output. -/
theorem initial (hmac : HmacSha512) (request : ratchet.InitialRatchetKdfRequest) :
    ((originalLocal hmac).ratchet_initial_ratchet_hkdf request).run = pure (.ok
      (RawCtxSourceHkdf.initialResponse (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac) request).bytes) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.scalar_generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.scalar_generation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.identity_generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.identity_generation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.ml_generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.ml_generation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.initial

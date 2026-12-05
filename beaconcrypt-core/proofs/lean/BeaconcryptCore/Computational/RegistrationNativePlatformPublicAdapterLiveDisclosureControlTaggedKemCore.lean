-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration
/-! An additive functional control family changes only the toy KEM's shared word. It preserves every old fixture and all source DH/HKDF/record algorithms. Encapsulation publicly computes this fixed word, so the construction supplies no KEM secrecy or recovery-completeness assertion; its purpose is a finite-source-graph semantic freshness control with explicit insecure primitive advantages. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (cipher)
attribute [local instance] material platform allocator ed

def kem (sharedTag : RootOutput) : PqxdhKemIndCca.MlKemScheme (baseSpec := PqxdhHypothesisWitness.Base) (SK := Unit) where
  keygen := pure (PqxdhHypothesisWitness.zeroKemKey, ())
  encaps _ := pure (PqxdhHypothesisWitness.zeroCiphertext, sharedTag)
  decaps _ _ := pure (some sharedTag)

noncomputable def setup (sharedTag : RootOutput) (hmac : HmacSha512) :=
  { RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac with kem := kem sharedTag }

@[instance_reducible] noncomputable def cryptography (sharedTag : RootOutput) (hmac : HmacSha512) : PublicWrapperPlatform.CryptoOperations :=
  { RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.cryptography hmac with
    encapsulate := fun _ _ rng => .ok (.Ok (cipher, sharedTag), rng)
    decapsulate := fun _ _ => .ok (.Ok sharedTag) }

@[instance_reducible] noncomputable def originalCrypto (sharedTag : RootOutput) (hmac : HmacSha512) :
    AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
  { RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalCrypto hmac with
    encapsulate := fun rng key before => ⟨pure ((cryptography sharedTag hmac).encapsulate rng key before)⟩
    decapsulate := fun input secret => ⟨pure ((cryptography sharedTag hmac).decapsulate input secret)⟩ }

noncomputable def representation (sharedTag : RootOutput) (hmac : HmacSha512) : RegistrationServerRoleBackend.ConvertedIdentity (setup sharedTag hmac) :=
  ⟨(RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac).converted,
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac).bytes⟩

/-- Every source DH/HKDF/AEAD operation is exactly the already checked control source. -/
theorem source (sharedTag : RootOutput) (hmac : HmacSha512) :
    (setup sharedTag hmac).source = (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).source := rfl

/-- Actual key generation keeps the same original public/secret object and distribution. -/
theorem keygen (sharedTag : RootOutput) (hmac : HmacSha512) :
    (setup sharedTag hmac).kem.keygen = (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac).kem.keygen := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.keygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.keygen

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
/-! Native primitive dictionaries for the separate live-disclosure control family retain the original sampled seed/scalar and derive their actual masked public keys and variable DH replies. Every HKDF leaf uses the supplied concrete HMAC. This functional source construction assumes no primitive security and proves no positive freshness by itself. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (errorInstance generator shared cipher kemPair parsedVector sealing)
open PqxdhSecretInputKdf PqxdhServerAuthWitnessDh
attribute [local instance] material platform allocator ed

noncomputable def keyPair (scalar : PqxdhJointGapDh.ScalarBytes) : beaconcrypt_crypto.crypto_kx.KeyPair :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord scalar, scalar⟩

noncomputable def signingPair (seed : PqxdhJointIdentity.IdentitySeed) : beaconcrypt_crypto.crypto_sign.KeyPair :=
  ⟨PqxdhRootTableInitialization.rootArray (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord seed), seed⟩

noncomputable def scalarValue (secret publicKey : Slice U8) : Std.Array U8 32#usize :=
  PqxdhRootTableInitialization.rootArray (agreement (normalize (TranscriptAuthParts.absSlice secret))
    (normalize (TranscriptAuthParts.absSlice publicKey)))

def expand (hmac : HmacSha512) (prk : HmacBlock) (info : Pqxdh.Bytes) (length : Nat) : Pqxdh.Bytes :=
  let first := hmac.eval prk (info ++ [1])
  let second := hmac.eval prk (first.toList ++ info ++ [2])
  (first.toList ++ second.toList ++ List.replicate length 0).take length

/-- Expansion at every requested length uses the supplied source HMAC literally. -/
theorem expanded (hmac : HmacSha512) (input info : Pqxdh.Bytes) (length : Nat) :
    expand hmac (extract hmac input) info length = PqxdhHypothesisWitness.hkdfOf hmac input info length := rfl

/-- Native allocation retains the exact original requested output length. -/
theorem expand_length (hmac : HmacSha512) (prk : HmacBlock) (info : Pqxdh.Bytes) (length : Nat) :
    (expand hmac prk info length).length = length := by
  simp only [expand, List.length_take, List.length_append, List.Vector.toList_length, List.length_replicate]
  omega

def expandedVector (hmac : HmacSha512) (width : Usize) (prk : HmacBlock) (info : Pqxdh.Bytes) : alloc.vec.Vec U8 :=
  ⟨(expand hmac prk info width.val).map ProtocolComposition.concreteByte, by
    rw [List.length_map, expand_length]
    scalar_tac⟩

noncomputable def signed (hmac : HmacSha512) (secret : material.EdSecretKey) (message : Slice U8) :
    core.result.Result (alloc.vec.Vec U8) Unit :=
  let bytes := ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac).sign
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret secret).toList
    (TranscriptAuthParts.absSlice message)).map ProtocolComposition.concreteByte
  if fits : bytes.length ≤ Usize.max then .Ok ⟨bytes, fits⟩ else .Err ()

@[instance_reducible] noncomputable def cryptography (hmac : HmacSha512) : PublicWrapperPlatform.CryptoOperations where
  errorToken := ()
  errorInstance := errorInstance
  kxSecretBytes secret := .ok (array 32#usize secret)
  convertPublic key := .ok (.Ok key)
  convertSecret seed := .ok (.Ok (array 32#usize seed))
  scalarMult secret key := .ok (.Ok (scalarValue secret key))
  kemPublicFromBytes input := .ok (parsedVector 1184#usize input)
  kemCipherFromBytes input := .ok (parsedVector 1088#usize input)
  kemCipherBytes input := .ok (array 1088#usize input)
  kemSharedBytes input := .ok (array 32#usize input)
  encapsulate _ _ rng := .ok (.Ok (cipher, shared), rng)
  decapsulate _ _ := .ok (.Ok shared)
  extract _ input := .ok (.Ok (PqxdhSecretInputKdf.extract hmac (TranscriptAuthParts.absSlice input)))
  expand width info prk := .ok (.Ok (expandedVector hmac width prk
    (match info with | .None => [] | .Some input => TranscriptAuthParts.absSlice input)))
  edPublicBytes key := .ok key
  edSign message secret := .ok (signed hmac secret message)
  kxPublicBytes key := .ok (array 32#usize key)
  kemPublicBytes key := .ok (array 1184#usize key)
  kxGenerate _ _ := .fail .panic

@[instance_reducible] noncomputable def localOperations (hmac : HmacSha512) : PublicWrapperPlatform.LocalOperations where
  auth_MldsaIdentity_public_key identity := .ok identity.publicKey
  auth_MldsaIdentity_sign_requested _ _ := .ok (.Some signature.to_slice)
  ratchet_initial_ratchet_hkdf request := .ok (RawCtxSourceHkdf.initialResponse
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac) request).bytes
  collections_KeyedHasher_Insts_CoreHashBuildHasherSipHasher13_build_hasher _ := .ok ()
  ratchet_execute_seal_request _ := .ok .None
  ratchet_execute_write_request _ := .ok .None

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.expanded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.expanded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.expand_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.expand_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.cryptography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.cryptography
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations

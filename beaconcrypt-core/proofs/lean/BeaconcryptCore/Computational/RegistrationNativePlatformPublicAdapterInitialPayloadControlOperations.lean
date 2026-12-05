-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers
/-! Literal primitive source dictionaries for the initialized eligibility control. Original source seed/scalar sampling uses the existing uniform oracle; opaque secret objects retain those exact bytes. Backend refusal remains available on the static unused RNG path. These deliberately insecure operations are not cryptographic assumptions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open AdapterPublicWrapperRustT (RustT)
attribute [local instance] material platform allocator ed

def errorInstance : core.error.Error Unit where
  fmtDisplayInst := ⟨fun _ formatter => .ok (.Ok (), formatter)⟩
  fmtDebugInst := ⟨fun _ formatter => .ok (.Ok (), formatter)⟩

def generator : rand_core.TryCryptoRng Unit Unit := ⟨⟨errorInstance,
  fun rng output => .ok (.Ok (), rng, output),
  fun rng => .ok (.Ok 0#u32, rng), fun rng => .ok (.Ok 0#u64, rng)⟩⟩

def zero : PqxdhJointGapDh.ScalarBytes := List.Vector.replicate 32 0
def shared : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
def cipher : PqxdhKemIndCca.MlKem768Ciphertext := List.Vector.replicate 1088 0

def keyPair (scalar : PqxdhJointGapDh.ScalarBytes) : beaconcrypt_crypto.crypto_kx.KeyPair := ⟨zero, scalar⟩
def signingPair (seed : PqxdhJointIdentity.IdentitySeed) : beaconcrypt_crypto.crypto_sign.KeyPair :=
  ⟨PqxdhRootTableInitialization.rootArray zero, seed⟩
def kemPair : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair := ⟨List.Vector.replicate 1184 0, ()⟩

def parsedVector (width : Usize) (input : Slice U8) :
    core.result.Result (List.Vector UInt8 width.val) Unit :=
  match parse width input with
  | .Err error => .Err error
  | .Ok bytes => .Ok (vector width bytes)

def expandedVector (width : Usize) (prk : PqxdhSecretInputKdf.HmacBlock) (info : Pqxdh.Bytes) : alloc.vec.Vec U8 :=
  ⟨(expand prk info width.val).map ProtocolComposition.concreteByte, by
    rw [List.length_map, expand_length]
    scalar_tac⟩

def signed (secret : material.EdSecretKey) (message : Slice U8) :
    core.result.Result (alloc.vec.Vec U8) Unit :=
  let bytes := (RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto.sign
    (PqxdhServerAuthControlWitness.wSecret secret).toList (TranscriptAuthParts.absSlice message)).map ProtocolComposition.concreteByte
  if fits : bytes.length ≤ Usize.max then .Ok ⟨bytes, fits⟩ else .Err ()

@[instance_reducible] def cryptography : PublicWrapperPlatform.CryptoOperations where
  errorToken := ()
  errorInstance := errorInstance
  kxSecretBytes secret := .ok (array 32#usize secret)
  convertPublic _ := .ok (.Ok (array 32#usize zero))
  convertSecret _ := .ok (.Ok (array 32#usize zero))
  scalarMult _ _ := .ok (.Ok (array 32#usize (List.Vector.replicate 32 1)))
  kemPublicFromBytes input := .ok (parsedVector 1184#usize input)
  kemCipherFromBytes input := .ok (parsedVector 1088#usize input)
  kemCipherBytes input := .ok (array 1088#usize input)
  kemSharedBytes input := .ok (array 32#usize input)
  encapsulate _ _ rng := .ok (.Ok (cipher, shared), rng)
  decapsulate _ _ := .ok (.Ok shared)
  extract _ input := .ok (.Ok (PqxdhSecretInputKdf.extract PqxdhHypothesisWitness.toyHmac (TranscriptAuthParts.absSlice input)))
  expand width info prk := .ok (.Ok (expandedVector width prk
    (match info with | .None => [] | .Some input => TranscriptAuthParts.absSlice input)))
  edPublicBytes key := .ok key
  edSign message secret := .ok (signed secret message)
  kxPublicBytes key := .ok (array 32#usize key)
  kemPublicBytes key := .ok (array 1184#usize key)
  kxGenerate _ _ := .fail .panic

@[instance_reducible] def sealing : AdapterSealPrimitive.Operations where
  Key := Std.Array U8 32#usize
  Nonce := Std.Array U8 12#usize
  Error := Unit
  fromKey input := .ok input
  fromNonce input := .ok input
  aead plaintext _ _ _ := .ok (.Ok (plaintext, (array 16#usize (List.Vector.replicate 16 0)).to_slice))

@[instance_reducible] def localOperations : PublicWrapperPlatform.LocalOperations where
  auth_MldsaIdentity_public_key identity := .ok identity.publicKey
  auth_MldsaIdentity_sign_requested _ _ := .ok (.Some signature.to_slice)
  ratchet_initial_ratchet_hkdf request := .ok (RawCtxSourceHkdf.initialResponse
    RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto request).bytes
  collections_KeyedHasher_Insts_CoreHashBuildHasherSipHasher13_build_hasher _ := .ok ()
  ratchet_execute_seal_request _ := .ok .None
  ratchet_execute_write_request _ := .ok .None

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.cryptography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.cryptography

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.localOperations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.localOperations

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto
/-! Concrete source types and deliberately insecure primitive data for a reachable initial-payload eligibility control. Material retains original seed/scalar bytes and owned ML credentials; functional containers retain complete logical contents. This foundational module alone is not a reachable-run or confidentiality result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open BeaconcryptCore.Refinement

/-- A concrete fixed-width ML public key; secrecy and authenticity are not asserted for this control source. -/
def publicKey : Std.Array U8 1952#usize := ⟨List.replicate 1952 0#u8, List.length_replicate ..⟩
def signature : Std.Array U8 3309#usize := ⟨List.replicate 3309 0#u8, List.length_replicate ..⟩

def source : RegistrationNativeMldsa.Source where
  SigningKey := Unit
  generate := pure (some (publicKey, ()))
  sign _ _ := pure (.Some signature.to_slice)
  verify _ _ _ _ := true

def credential : RegistrationNativeMldsa.Credential source := ⟨publicKey, ()⟩

@[instance_reducible] def material : PublicWrapperPlatform.Material where
  EdSecretKey := PqxdhJointIdentity.IdentitySeed
  KxPublicKey := PqxdhJointIdentity.PeerEncoding
  KxSecretKey := PqxdhJointGapDh.ScalarBytes
  KemPublicKey := PqxdhKemIndCca.MlKem768PublicKey
  KemSecretKey := Unit
  KemCiphertext := PqxdhKemIndCca.MlKem768Ciphertext
  KemSharedSecret := PqxdhKemIndCca.MlKemSharedSecret
  KdfPrk := PqxdhSecretInputKdf.HmacBlock
  MldsaIdentity := RegistrationNativeMldsa.Credential source
  KeygenError := Unit
  SignError := Unit

@[instance_reducible] def platform : PublicWrapperPlatform.Platform where
  Arc := fun T => T
  arcView := id
  Hasher := Unit
  HashState := Unit
  Allocator := Unit
  Map := fun K V _ _ => K → Option V
  Set := fun K _ _ => K → Bool
  Occupied := fun K V _ _ => (K → Option V) × K × V
  Vacant := fun K V _ _ => (K → Option V) × K
  ReserveError := Unit

@[instance_reducible] def allocator : PublicWrapperPlatform.Allocator where
  Capability := fun _ => Unit
  defaultCapability := ()

@[instance_reducible] def ed : AdapterInitEdPrimitive.Operations where
  PublicKey := Std.Array U8 32#usize
  Error := Unit
  parse bytes := match PqxdhServerAuthExperiment.toWord32 (TranscriptAuthParts.absSlice bytes) with
    | none => .ok (.Err ())
    | some key => .ok (.Ok key)
  verify signed key := .ok (RegistrationAuthenticationShared.openedBytes
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto.verify (PqxdhRefinement.absBytes key) (TranscriptAuthParts.absSlice signed)))

attribute [local instance] material platform allocator ed

def view : AdapterPublicWrapperState.MaterialView source Unit where
  edPublic := id
  edSecret := id
  kxPublic := PqxdhRootTableInitialization.rootArray
  kxSecret := id
  kemPublic := id
  kemSecret := id
  mldsa := id

def views : AdapterPublicWrapperStorage.Views where
  peer := id
  replay := id

/-- The concrete primitive generation succeeds with its actual owned credential and no coin request. -/
theorem generated : RegistrationNativeMldsa.generate source = pure (some credential) := rfl

/-- Actual source signing retains the literal request and produces a fixed-width reply on every callback; no complete publication result is assumed. -/
theorem signed (request : registration.MldsaSigningRequest) :
    source.sign credential.secret request = pure (.Some signature.to_slice) := rfl

/-- The same complete opaque credential is retained by the source material representation. -/
theorem credential_view : view.mldsa credential = credential := rfl

/-- The source collection view reads the exact queried peer. -/
theorem peer_view (peers : AdapterPublicWrapperStorage.PeerMap) (identifier : U64) :
    views.peer peers identifier = peers identifier := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.generated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.signed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.credential_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.credential_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.peer_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.peer_view

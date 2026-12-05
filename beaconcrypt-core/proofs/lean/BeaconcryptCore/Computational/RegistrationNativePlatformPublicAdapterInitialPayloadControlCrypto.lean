-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhServerAuthControlWitness
/-! The source eligibility control reuses the deliberately insecure registration control primitives with the primitive shapes required by the current source. A malformed Ed public key is rejected before opening, and secret conversion returns an actual32-byte object. Typed32-byte attached verification, public identities, all nonzero DH results and original KEM/HKDF operations are preserved. No security assumption is asserted for this fixture. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto
open PqxdhServerAuthControlWitness
open PqxdhHypothesisWitness PqxdhJointIdentity PqxdhJointGapDh

def crypto : Pqxdh.Crypto := { wCrypto with
  xsk := fun _ => List.replicate 32 0
  verify := fun key signed => if key.length = 32 then wCrypto.verify key signed else none
  verify_sign := by
    intro secret message
    simp only [wCrypto.edPub_length, ite_true]
    exact wCrypto.verify_sign secret message }

/-- Malformed source public keys are rejected by the same functional verifier used in the control's native execution. -/
theorem malformed (key signed : Pqxdh.Bytes) (wrong : key.length ≠ 32) : crypto.verify key signed = none := by
  simp only [crypto, ite_eq_right wrong]

/-- Typed source public keys retain the exact existing attached verifier. -/
theorem typed (key : PqxdhEd25519EufCma.Ed25519PublicKey) (signed : Pqxdh.Bytes) :
    crypto.verify key.toList signed = wCrypto.verify key.toList signed := by
  simp only [crypto, List.Vector.toList_length, ite_true]

theorem wiring : SourceWiring crypto wJoint wSecret where
  edPublic := wWiring.edPublic
  xPublic := wWiring.xPublic
  attachedSign := wWiring.attachedSign
  verifyAttached := by
    intro key message signature
    simpa only [crypto, List.Vector.toList_length, ite_true] using wWiring.verifyAttached key message signature
  staticDh := wWiring.staticDh

/-- The fixture retains the source HKDF prefix contracts within each root, initialization and message domain. -/
theorem prefix_consistent : PqxdhJointKdf.ProductionHkdfPrefixConsistent crypto where
  rootPrefix := w_prefix.rootPrefix
  initialPrefix := w_prefix.initialPrefix
  ratchetPrefix := w_prefix.ratchetPrefix

def fixedSource : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource := ⟨crypto, prefix_consistent⟩

noncomputable def setup : PqxdhServerAuthExperiment.Setup Base Unit where
  source := fixedSource
  hmac := toyHmac
  joint := wJoint
  secretOfSeed := wSecret
  wiring := wiring
  serverDomain := wServerDomain
  beaconDomain := wBeaconDomain
  kem := toyKem
  baseImpl := baseImpl
  serverKeyId := 0#u64

/-- Source converted-secret objects have their actual required32-byte shape. -/
theorem converted_secret (secret : Pqxdh.Bytes) : crypto.xsk secret = List.replicate 32 0 := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.malformed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.malformed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.wiring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.wiring

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.prefix_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.prefix_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.converted_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.converted_secret

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto
import BeaconcryptCore.Computational.PqxdhServerAuthAssumptions
/-! A source-compatible functional control family combines the masked two-preimage agreement with a supplied concrete HMAC. Secret conversion retains the sampled source seed rather than replacing it with a constant. Prefix/full HKDF laws are constructed algorithmically. This deliberately insecure fixture asserts no small primitive advantages, native wrapper success or positive freshness. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto
open PqxdhJointIdentity PqxdhJointGapDh PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhHypothesisWitness PqxdhServerAuthWitnessDh

/-- Source 64-byte Ed material converts through its literal first 32 source bytes. -/
def converted (secret : Pqxdh.Bytes) : RootOutput := normalize (secret.take 32)

noncomputable def crypto (hmac : HmacSha512) : Pqxdh.Crypto :=
  { RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto with
    edPub := fun secret => RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey (converted secret).toList
    xsk := fun secret => (converted secret).toList
    xpkConv := some
    xpub := RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey
    x25519 := rawAgreement
    hkdf := hkdfOf hmac
    verify_sign := by
      intro secret message
      simp [RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto,
        PqxdhServerAuthControlWitness.wCrypto,
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey]
    conv_agree := fun _ => rfl
    dh_comm := RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.raw_comm
    edPub_length := fun secret => (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord
      (normalize (converted secret).toList)).toList_length
    xpub_length := fun secret => (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord (normalize secret)).toList_length
    x25519_length := fun a b => (agreement (normalize a) (normalize b)).toList_length
    hkdf_length := hkdfOf_length hmac }

/-- The same control retains the complete accepted peer-class law. -/
theorem class_law (hmac : HmacSha512) : PqxdhServerAuthAssumptions.X25519ClassLaw (crypto hmac) :=
  fun a left right same b => raw_class a b left right same

/-- The original full scalar space still has at most the accepted 64 preimages, with the stronger actual bound 2. -/
theorem scalar_spread (hmac : HmacSha512) : PqxdhServerAuthAssumptions.X25519ScalarSpread (crypto hmac) :=
  fun peer value _ => (raw_fiber_card peer value).trans (by decide)

/-- Every actual honest control DH result is nonzero under the masked public representation. -/
theorem nonzero_honest (hmac : HmacSha512) : PqxdhServerAuthAssumptions.NonzeroHonestDh (crypto hmac) :=
  fun a b => raw_nonzero a (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey b)

/-- The root, initialization and message outputs are prefixes within their respective domains. -/
theorem prefix_consistent (hmac : HmacSha512) : PqxdhJointKdf.ProductionHkdfPrefixConsistent (crypto hmac) :=
  ⟨fun input => hkdfOf_prefix hmac input _ 32 (by decide),
    fun input => hkdfOf_prefix hmac input _ 64 (by decide),
    fun input => hkdfOf_prefix hmac input _ 64 (by decide)⟩

noncomputable def source (hmac : HmacSha512) : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource :=
  ⟨crypto hmac, prefix_consistent hmac⟩

/-- All full source outputs use the exact supplied HMAC, without a table-security assertion. -/
theorem full_correct (hmac : HmacSha512) : SourceFullCorrect (source hmac) hmac :=
  fun domain input => Subtype.ext (hkdfOf_full hmac domain input)

/-- The 32-byte source root uses that same HMAC construction. -/
theorem root_correct (hmac : HmacSha512) : SourceRootCorrect (source hmac) hmac := hkdfOf_root hmac

/-- The source Ed representation retains the complete original sampled seed in both fixed halves. -/
def secret (seed : IdentitySeed) : List.Vector UInt8 64 := ⟨seed.toList ++ seed.toList, by simp⟩

/-- Actual fixed-width conversion recovers that same sampled seed, without a constant replacement. -/
theorem secret_converted (seed : IdentitySeed) : converted (secret seed).toList = seed := by
  have first : (secret seed).toList.take 32 = seed.toList := by
    change (seed.toList ++ seed.toList).take 32 = seed.toList
    simp
  unfold converted
  rw [first, normalize_word]

noncomputable def joint (hmac : HmacSha512) : Primitives where
  publicKeys seed := ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord seed,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord seed⟩
  sign _ _ := List.Vector.replicate 64 0
  verify _ _ _ := true
  staticDh seed peer := sourceDhReply (crypto hmac) (secret seed).toList peer

/-- The nonconstant source identity and its native joint public interface agree for every original sampled seed. -/
theorem wiring (hmac : HmacSha512) : SourceWiring (crypto hmac) (joint hmac) secret where
  edPublic seed := by
    change (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord seed).toList =
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey (converted (secret seed).toList).toList
    rw [secret_converted]
    unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey
    rw [normalize_word]
  xPublic seed := by
    change (RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicWord seed).toList =
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey (converted (secret seed).toList).toList
    rw [secret_converted]
    unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlDh.publicKey
    rw [normalize_word]
  attachedSign _ _ := by
    simp [joint, crypto, RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto,
      PqxdhServerAuthControlWitness.wCrypto, PqxdhEd25519EufCma.attachSignature]
  verifyAttached _ _ _ := by
    simp [joint, crypto, RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto,
      PqxdhServerAuthControlWitness.wCrypto, PqxdhEd25519EufCma.attachSignature]
  staticDh _ _ := rfl

/-- Actual static DH is available on every source-width peer under this same joint family. -/
theorem joint_available (hmac : HmacSha512) (seed : IdentitySeed) (peer : PeerEncoding) :
    ((joint hmac).staticDh seed peer).isSome = true := by
  simp only [joint, sourceDhReply, crypto, List.Vector.toList_mk, raw_nonzero, ↓reduceIte]
  rfl

/-- Actual scalar DH retains the same unconditional nonzero source reply. -/
theorem scalar_available (hmac : HmacSha512) (scalar : ScalarBytes) (peer : PeerEncoding) :
    (sourceScalarDh (crypto hmac) scalar peer).isSome = true := by
  simp only [sourceScalarDh, crypto, List.Vector.toList_mk, raw_nonzero, ↓reduceIte]
  rfl

noncomputable def serverDomain (hmac : HmacSha512) : PqxdhServerStaticDhSource.PublicDomain (joint hmac) where
  accepts _ := true
  available := joint_available hmac

noncomputable def beaconDomain (hmac : HmacSha512) :
    PqxdhPhase2GapDhSource.PublicDomain (sourceInterface (crypto hmac) (joint hmac) secret (wiring hmac)) where
  accepts _ := true
  available := scalar_available hmac
  nonzero := PqxdhServerAuthAssumptions.sourceScalarDh_nonzero (crypto hmac)

/-- This source family retains the same original KEM and initialization interface; native representation contracts remain to be constructed separately. -/
noncomputable def setup (hmac : HmacSha512) : PqxdhServerAuthExperiment.Setup Base Unit where
  source := source hmac
  hmac := hmac
  joint := joint hmac
  secretOfSeed := secret
  wiring := wiring hmac
  serverDomain := serverDomain hmac
  beaconDomain := beaconDomain hmac
  kem := toyKem
  baseImpl := baseImpl
  serverKeyId := 0#u64

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.class_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.class_law

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.scalar_spread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.scalar_spread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.nonzero_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.nonzero_honest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.prefix_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.prefix_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.root_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.root_correct

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret_converted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret_converted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.wiring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.wiring

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.joint_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.joint_available

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.scalar_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.scalar_available

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup

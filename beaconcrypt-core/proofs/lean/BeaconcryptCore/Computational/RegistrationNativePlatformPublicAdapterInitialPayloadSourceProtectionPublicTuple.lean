-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePrekeyCoherence
import BeaconcryptCore.Computational.RegistrationNativeIdentityOriginLedger
/-! The original publicly verified candidate either has the actual retained owner's scalar-derived prekey or supplies a detached changed-prekey witness under that owner's generated Ed identity. This is a source event split before any KDF change. It does not equate broad eligibility with pin equality or claim an origin probability bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple
open BeaconcryptCore.Refinement
variable {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Public identity parsing derives equality of the accepted identity field, without injectivity of the generated public-key function. -/
theorem identity (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (candidate : PqxdhEd25519EufCma.Phase1Candidate)
    (keys : PqxdhEd25519EufCma.Ed25519PublicKey × PqxdhEd25519EufCma.Phase1KeyTuple)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (verified : PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto candidate = some keys)
    (encoding : candidate.identityKey = PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519) :
    keys.1 = (setup.joint.publicKeys owner.identitySeed).ed25519 := by
  have detached := RegistrationNativeIdentityOriginLedger.source_detached setup shortRejects candidate keys.1 keys.2 verified
  have encoded := (PqxdhEd25519EufCma.acceptPhase1Candidate_some_witness setup.joint.verify candidate keys.1 keys.2 detached).1
  have parsed := congrArg PqxdhEd25519EufCma.parseIdentity (encoded.symm.trans encoding)
  simpa only [PqxdhEd25519EufCma.parseIdentity_encodedIdentity, Option.some.injEq] using parsed

/-- The actual scalar-derived pin is retained on the good branch; the other branch is an ordinary original-source changed-prekey witness. -/
theorem split (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
      bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
    (candidate : PqxdhEd25519EufCma.Phase1Candidate)
    (keys : PqxdhEd25519EufCma.Ed25519PublicKey × PqxdhEd25519EufCma.Phase1KeyTuple)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (verified : PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto candidate = some keys)
    (encoding : candidate.identityKey = PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519)
    (coherent : RegistrationNativePrekeyCoherence.Coherent setup owner) :
    (PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto candidate).map (fun actual => actual.2.prekey) =
        some (setup.dh.publicKey owner.prekeyScalar) ∨
      ∃ decoded, PqxdhEd25519EufCma.acceptPhase1Candidate setup.joint.verify candidate =
          some ((setup.joint.publicKeys owner.identitySeed).ed25519, decoded) ∧
        decoded.prekey ≠ PqxdhPhase2InputBytes.word owner.prekeyPublic := by
  classical
  by_cases same : keys.2.prekey = PqxdhPhase2InputBytes.word owner.prekeyPublic
  · left
    rw [verified, Option.map_some, same, coherent, PqxdhPhase2InputBytes.word_rootArray]
  · right
    refine ⟨keys.2, ?_, same⟩
    have detached := RegistrationNativeIdentityOriginLedger.source_detached setup shortRejects candidate keys.1 keys.2 verified
    rw [identity setup shortRejects candidate keys owner verified encoding] at detached
    exact detached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.identity
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.split
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple

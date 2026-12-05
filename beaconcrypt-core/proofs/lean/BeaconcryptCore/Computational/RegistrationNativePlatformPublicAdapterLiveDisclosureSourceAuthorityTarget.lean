-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory
import BeaconcryptCore.Computational.RegistrationNativeKemPublicTarget
/-! The actual historical raw authentication and the broad public accepted candidate select the same native identity bytes. This joins the computed Ed authority membership to the public candidate; Beacon Init has no ML authority. The full initialized challenge wrapper is composed separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget
open BeaconcryptCore.Refinement
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire

/-- The actual historical Auth and its public selected input fix an honest Ed signing authority and no Beacon ML authority. -/
theorem at_accept (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source)
    (authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (present : owner ∈ current.beacons)
    (good : RegistrationNativePlatformPublicAdapterLiveDisclosureRootIdentityHistory.Good authentication)
    (raw : Pqxdh.Bytes) (sameRaw : TranscriptAuthParts.absSlice authentication.packet = raw)
    (accepted : PqxdhEd25519EufCma.Phase1Candidate)
    (candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw = some accepted)
    (encoding : accepted.identityKey = PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519) :
    ∃ packet, RegistrationNativeWire.readInit wire (TranscriptAuthParts.absSlice authentication.packet) = some packet ∧
      owner.identitySeed ∈ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial
        setup created credential current authentication).edAuthorities ∧
      ∀ secret, secret ∈ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial
        setup created credential current authentication).mlAuthorities ↔ False := by
  obtain ⟨packet, decoded, matching⟩ := good
  have rawDecoded : RegistrationNativeWire.readInit canonical raw = some packet := by
    simpa only [sameRaw, RegistrationNativeWire.readInit, RegistrationNativePlatformOrdinaryExperiment.canonicalWire] using decoded
  have fromSource := RegistrationNativeKemPublicTarget.candidate_read canonical raw packet rawDecoded
  have candidateEq : RegistrationRootInput.candidate packet = accepted := Option.some.inj (fromSource.symm.trans candidate)
  have actualEncoding : PqxdhRefinement.absBytes packet.identity_key =
      PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519 := by
    simpa only [← candidateEq, RegistrationRootInput.candidate] using encoding
  exact ⟨packet, decoded,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ed
      setup created credential current authentication packet owner present matching actualEncoding,
    fun secret => RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ml_iff
      setup created credential current authentication secret⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget.at_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityTarget.at_accept

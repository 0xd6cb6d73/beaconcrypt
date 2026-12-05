-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities
import BeaconcryptCore.Computational.RegistrationAuthenticationIdentityFields
/-! The actual decoded Beacon Init identity selects every matching retained source seed. Beacon Init has no ML signing authority; the separately authenticated Server response retains its actual pinned ML credential. Public-key aliases remain included without enrollment or key injectivity assumptions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership
open BeaconcryptCore.Refinement
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The original parsed identity and literal authenticated token put the retained honest owner in the computed source authority inventory. -/
theorem initial_ed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source)
    (authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
    (packet : registration.InitPacket) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (present : owner ∈ current.beacons)
    (matching : RegistrationAuthenticationParsedIdentity.Matches packet.identity_key
      authentication.registration.agreement.pending.beacon_identity_public_key)
    (encoding : PqxdhRefinement.absBytes packet.identity_key =
      PqxdhEd25519EufCma.encodedIdentity (setup.joint.publicKeys owner.identitySeed).ed25519) :
    owner.identitySeed ∈ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial
      setup created credential current authentication).edAuthorities := by
  change owner.identitySeed ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ed setup created current _
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.beacon_ed setup created current _ owner present
    (RegistrationAuthenticationIdentityFields.public_key packet.identity_key _ _ matching encoding).symm

/-- Beacon Init has no ML signing authority in the current protocol. -/
theorem initial_ml_iff (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source)
    (authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
    (secret : source.SigningKey) :
    secret ∈ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.initial
      setup created credential current authentication).mlAuthorities ↔ False := by
  change secret ∈ (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.packetMl authentication).toList.flatMap
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.ml credential current) ↔ False
  simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorities.packetMl]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ml_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuthorityMembership.initial_ml_iff

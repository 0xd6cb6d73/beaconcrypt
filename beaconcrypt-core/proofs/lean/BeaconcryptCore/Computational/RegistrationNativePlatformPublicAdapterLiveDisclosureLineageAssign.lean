-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall
/-! Exact source field updates preserve coverage of prior root receipts and assign only the actual installed handle. These structural lemmas are instantiated with supported source Build/Finish operations separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner kernel)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (origins CoveredObjects RecordedObjects)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier (PositionedObjects)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {R : Type}
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State

/-- A source installation with no other new stream preserves all actual birth witnesses and assigns its own receipt at the actual target. -/
theorem assign (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (views : AdapterPublicWrapperStorage.Views)
    (shadow : Shadow) (owner : RecordOwner) (origin : Origin) (before after : Objects)
    (prior : RecordedObjects source views shadow before)
    (inherited : ∀ other current, kernel views other after = some current →
      other = owner ∨ ∃ previous, kernel views other before = some previous)
    (positioned : PositionedObjects source.crypto views
      (Function.update (origins source shadow) owner
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins source origin.birth)) after) :
    RecordedObjects source views {shadow with roots := Function.update shadow.roots owner (some origin)} after := by
  constructor
  · intro other current selected
    by_cases same : other = owner
    · subst other
      exact ⟨origin, Function.update_self _ _ _⟩
    · obtain impossible | ⟨previous, present⟩ := inherited other current selected
      · exact (same impossible).elim
      · obtain ⟨old, recorded⟩ := prior.1 other previous present
        exact ⟨old, (Function.update_of_ne same _ _).trans recorded⟩
  · rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.origins_update]
    exact positioned

/-- The actual Server peer-map insertion cannot introduce any other stream, and leaves all Beacon slots untouched. -/
theorem server_inherited (views : AdapterPublicWrapperStorage.Views) (identifier : U64)
    (before after : Objects) (remote : AdapterPublicWrapperStorage.Remote ed.PublicKey)
    (peers : views.peer after.server.known_ids = Function.update (views.peer before.server.known_ids) identifier (some remote))
    (beacons : after.beacons = before.beacons) :
    ∀ owner current, kernel views owner after = some current →
      owner = .serverPeer identifier ∨ ∃ previous, kernel views owner before = some previous := by
  intro owner current selected
  cases owner with
  | serverPeer other =>
    by_cases same : other = identifier
    · exact Or.inl (congrArg RecordOwner.serverPeer same)
    · right
      refine ⟨current, ?_⟩
      change ((views.peer after.server.known_ids other).bind fun remote => remote.peer.ratchet.refined.kernel) = some current at selected
      rw [peers, Function.update_of_ne same] at selected
      exact selected
  | beacon index =>
    right
    refine ⟨current, ?_⟩
    change (after.beacons index).bind (fun owner => RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel owner.state) = some current at selected
    rw [beacons] at selected
    exact selected

/-- Whole source positions combine the actual new Server map with the untouched Beacon table. -/
theorem server_positioned (crypto : Pqxdh.Crypto) (views : AdapterPublicWrapperStorage.Views)
    (old : RecordOwner → RatchetChain × RatchetChain) (identifier : U64) (new : RatchetChain × RatchetChain)
    (before after : Objects) (prior : PositionedObjects crypto views old before)
    (positioned : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.ServerPositioned crypto views
      (Function.update (fun other => old (.serverPeer other)) identifier new) after.server)
    (beacons : after.beacons = before.beacons) :
    PositionedObjects crypto views (Function.update old (.serverPeer identifier) new) after := by
  classical
  intro owner current selected
  cases owner with
  | serverPeer other =>
    have actual := positioned other current selected
    by_cases same : other = identifier
    · subst other
      simpa only [Function.update_self] using actual
    · simpa only [Function.update_of_ne same, Function.update_of_ne (fun equal => same (RecordOwner.serverPeer.inj equal))] using actual
  | beacon index =>
    have present : kernel views (.beacon index) before = some current := by
      simpa only [kernel, beacons] using selected
    have different : (RecordOwner.beacon index) ≠ .serverPeer identifier := by intro impossible; cases impossible
    simpa only [Function.update_of_ne different] using prior (.beacon index) current present

/-- Updating one actual Beacon object cannot create a stream in any other owner slot. -/
theorem beacon_inherited (views : AdapterPublicWrapperStorage.Views) (index : Nat)
    (before after : Objects) (current : beaconcrypt_public_wrapper.beacon.Beacon)
    (server : after.server = before.server)
    (beacons : after.beacons = Function.update before.beacons index (some current)) :
    ∀ owner kernel, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner after = some kernel →
      owner = .beacon index ∨ ∃ previous, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner before = some previous := by
  intro owner currentKernel selected
  cases owner with
  | serverPeer identifier =>
    right
    exact ⟨currentKernel, by simpa only [kernel, server] using selected⟩
  | beacon other =>
    by_cases same : other = index
    · exact Or.inl (congrArg RecordOwner.beacon same)
    · right
      refine ⟨currentKernel, ?_⟩
      simpa only [kernel, beacons, Function.update_of_ne same] using selected

/-- The installed Beacon kernel has its own birth positions and all other source streams retain their previous positions. -/
theorem beacon_positioned (crypto : Pqxdh.Crypto) (views : AdapterPublicWrapperStorage.Views)
    (old : RecordOwner → RatchetChain × RatchetChain) (index : Nat) (new : RatchetChain × RatchetChain)
    (before after : Objects) (current : beaconcrypt_public_wrapper.beacon.Beacon) (newKernel : ConcreteRatchetKernel)
    (prior : PositionedObjects crypto views old before)
    (positioned : RawCtxPositionedOwner.Positioned crypto new.1 new.2 newKernel)
    (retained : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel current.state = some newKernel)
    (server : after.server = before.server)
    (beacons : after.beacons = Function.update before.beacons index (some current)) :
    PositionedObjects crypto views (Function.update old (.beacon index) new) after := by
  classical
  intro owner actual selected
  cases owner with
  | serverPeer identifier =>
    have present : kernel views (.serverPeer identifier) before = some actual := by
      simpa only [kernel, server] using selected
    have different : (RecordOwner.serverPeer identifier) ≠ .beacon index := by intro impossible; cases impossible
    simpa only [Function.update_of_ne different] using prior (.serverPeer identifier) actual present
  | beacon other =>
    by_cases same : other = index
    · subst other
      have equal : newKernel = actual := by
        simpa only [kernel, beacons, Function.update_self, Option.bind_some, retained, Option.some.injEq] using selected
      rw [← equal, Function.update_self]
      exact positioned
    · have present : kernel views (.beacon other) before = some actual := by
        simpa only [kernel, beacons, Function.update_of_ne same] using selected
      simpa only [Function.update_of_ne (fun equal => same (RecordOwner.beacon.inj equal))] using prior (.beacon other) actual present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.assign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.assign
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.server_inherited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.server_inherited
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.server_positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.server_positioned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.beacon_inherited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.beacon_inherited
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.beacon_positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAssign.beacon_positioned

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
import BeaconcryptCore.Computational.RegistrationNativePlatformExtractedSdkCarrier
/-! Exact selected-field correspondences from the maintained actual-source carrier. Successful-session token addresses, logical Beacon addresses, and native world slots remain distinct. These local read laws are intended for internal adaptive source transport; they are not whole-game equality premises or secrecy assumptions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Secret BeaconField beaconSecret)
open RegistrationNativePlatformExtractedSdkCarrier (Carrier)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}
variable (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
variable (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (current : RegistrationNativeExperiment.State n KemSK source × P)
variable (carrier : Carrier (R := R) view views joint created credential current)

private theorem beacon_bind {X : Type} (index : Nat)
    (left : beaconcrypt_public_wrapper.beacon.Beacon → Option X)
    (right : RegistrationNativeBeaconFrontend.Owner source → Option X)
    (same : ∀ self owner,
      AdapterPublicWrapperState.Beacon view joint current.1.pool self owner
        current.1.server.world.world.1.owners[owner.worldOwner]? → left self = right owner) :
    (carrier.objects.beacons index).bind left = (current.1.beacons[index]?).bind right := by
  have table := carrier.beacons index
  cases found : current.1.beacons[index]?
  all_goals simp_all only [Option.bind_none, Option.bind_some]
  obtain ⟨self, present, related⟩ := table
  simpa only [present, Option.bind_some] using same self _ related

private theorem beacon_map {X : Type} (index : Nat)
    (left : beaconcrypt_public_wrapper.beacon.Beacon → X)
    (right : RegistrationNativeBeaconFrontend.Owner source → X)
    (same : ∀ self owner,
      AdapterPublicWrapperState.Beacon view joint current.1.pool self owner
        current.1.server.world.world.1.owners[owner.worldOwner]? → left self = right owner) :
    (carrier.objects.beacons index).map left = (current.1.beacons[index]?).map right := by
  simpa only [Option.map_eq_bind, Function.comp_def] using beacon_bind view views joint created credential current carrier index
    (fun self => some (left self)) (fun owner => some (right owner))
    (fun self owner related => congrArg some (same self owner related))

/-- Source objects grant exactly the native phase-guarded current DH/KEM read, never historical pool availability alone. -/
theorem beacon_field (index : Nat) (field : BeaconField) :
    (carrier.objects.beacons index).bind (fun self => beaconSecret view field self.state) =
      (current.1.beacons[index]?).bind
        (fun owner => RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret current.1.pool field owner) := by
  exact beacon_bind view views joint created credential current carrier index _ _
    (fun self owner related => RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_secret
      view current.1.pool owner self.state _ related.phase field)

/-- The source token map selects the actual successful-session list; raw acceptance ordinals are not used. -/
theorem token_registration (handle : Nat) :
    (carrier.objects.tokens handle).map (fun token => token.registration) =
      (current.1.server.sessions[handle]?).join := by
  have table := carrier.tokens handle
  cases found : current.1.server.sessions[handle]?
  all_goals simp_all
  case some optional =>
    cases optional
    all_goals simp_all [AdapterPublicWrapperState.Token]
    exact table.elim (fun token fields => ⟨token, fields.1, fields.2.1⟩)

/-- Every selected token field projection, including root and full root input, comes from that same actual successful-session entry. -/
theorem token_projection {X : Type} (handle : Nat) (project : peer.ConsumedRegistration → X) :
    (carrier.objects.tokens handle).map (fun token => project token.registration) =
      (current.1.server.sessions[handle]?).join.map project := by
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map project)
    (token_registration view views joint created credential current carrier handle)

/-- A logical Beacon read follows its actual native world slot, including inactive and absent owners. -/
theorem beacon_kernel (index : Nat) :
    (carrier.objects.beacons index).bind
      (fun self => RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel self.state) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (.beacon index) current.1 := by
  exact beacon_bind view views joint created credential current carrier index _ _
    (fun self owner related => RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_kernel
      view current.1.pool owner self.state _ related.phase)

/-- Beacon identity disclosure is selected by the actual source object and its maintained owner, not public-key search. -/
theorem beacon_identity (index : Nat) :
    (carrier.objects.beacons index).map
      (fun self => (Secret.identity (view.edSecret self.identity_key.secret_key) : Secret source KemSK)) =
      (current.1.beacons[index]?).map (fun owner => Secret.identity owner.identitySeed) := by
  exact beacon_map view views joint created credential current carrier index _ _
    (fun _ _ related => congrArg Secret.identity related.identitySecret)

/-- Both Server signing-identity fields come from the actual shared ServerIdentity. -/
theorem server_fields :
    view.edSecret (platform.arcView carrier.objects.server.identity).identity_key.secret_key = created.seed ∧
      (view.mldsa (platform.arcView carrier.objects.server.identity).mldsa_identity).secret = credential.secret :=
  ⟨carrier.server.identity.secret, congrArg (fun value => value.secret) carrier.server.identity.mldsa⟩

omit material platform ed in
private theorem peer_kernel {PublicKey : Type} (selected : Option (AdapterPublicWrapperStorage.Remote PublicKey)) :
    selected.bind (fun remote => remote.peer.ratchet.refined.kernel) =
      (selected.bind AdapterPublicWrapperStorage.peerView).map RawCtxServerRouting.Peer.kernel := by
  cases selected <;> simp [AdapterPublicWrapperStorage.peerView, Option.map_map, Function.comp_def]

/-- A Server read selects the actual source peer entry and the same native peer kernel, including absence. -/
theorem server_kernel (identifier : U64) :
    (views.peer carrier.objects.server.known_ids identifier).bind (fun remote => remote.peer.ratchet.refined.kernel) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (.serverPeer identifier) current.1 := by
  obtain ⟨records, installed, sender, identity, peers⟩ := carrier.server.peers
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, installed, Option.bind_some,
    peer_kernel, (peers identifier).1]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_field
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_registration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_registration
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_projection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_kernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.beacon_identity
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.server_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.server_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.server_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.server_kernel

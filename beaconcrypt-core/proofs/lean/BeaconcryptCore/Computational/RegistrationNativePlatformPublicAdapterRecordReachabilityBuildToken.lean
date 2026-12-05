-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux
import BeaconcryptCore.Computational.RegistrationNativeStartupIdentity
import BeaconcryptCore.Computational.RegistrationNativeServerPinStartup

/-! The actual tagged registration prefix retains its generated Server construction while running the same ordinary experiment. These retained outcomes relate the decoded Build response to the exact source token and pending Beacon. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux (build_fields bundle_fields accept_receipt)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept

local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "cacheOf" => RegistrationNativeWorldCache.cache
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control

/-- Keep the actual Server construction alongside the same ordinary registration-prefix result. -/
noncomputable def createdOutcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    ProbComp (Option (Created × (((Option Response × Ledger) × Native) × Unit))) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  do
    let initialized ← RegistrationNativeExperiment.start (n := n) (taggedSetup sharedTag hmac) control ensureInit 0 0#u64
    match initialized with
    | none => pure none
    | some initial =>
      let result ← (RegistrationNativePlatformOrdinaryExperiment.run (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation initial.created control initial.credential
        (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
        (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
        (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds .P
        (RegistrationNativePlatformPublicAdapterInterface.compile .P (simulateQ (modeEmbed .P)
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId)))
        initial.state).run ()
      pure (some (initial.created, result))

/-- Dropping the Server construction recovers exactly the ordinary registration-prefix outcomes. -/
theorem created_outcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    Option.map Prod.snd <$> createdOutcomes (n := n) sharedTag hmac bounds =
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.outcomes (n := n) sharedTag hmac bounds := by
  simp only [createdOutcomes, RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.outcomes, map_bind]
  apply bind_congr
  intro initialized
  cases initialized <;> simp only [map_pure, map_bind, Option.map_none, Option.map_some]

private theorem typed_fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native) (empty : before.server.consumed = [])
    (configuredPin : before.server.pin.binding.identity_public_key = edPin)
    (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (encoded : Pqxdh.Bytes) (reply : result.1.1 = .ok (some (1#u64, encoded)))
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program edPin mlPin keyId payload)).run before).run previous)) :
    ∃ response owner pending oneTime token pin,
      result.1.2.beacons[before.beacons.length]? = some owner ∧ owner.phase = .initSent pending oneTime ∧
      RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response) ∧
      Nonempty (RegistrationNativeMatchedServerInput.Receipt (n := n) (taggedSetup sharedTag hmac) checks wire route
        (taggedRepresentation sharedTag hmac) created owner oneTime token pin (cacheOf result.1.2)) ∧
      (RegistrationNativeWire.responsePacket response).public.identity_key = edPin ∧
      (RegistrationNativeWire.responsePacket response).public.ephemeral_key = token.agreement.pending.ephemeral_public_key ∧
      (RegistrationNativeWire.responsePacket response).public.kem_cipher_text = token.agreement.pending.kem_ciphertext ∧
      pending.control.expected_server_binding.identity_public_key = (RegistrationNativeWire.responsePacket response).public.identity_key := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, createCall, following⟩ := supported
  obtain ⟨prior, createdReply, present, fresh, pinEq, _publicKey, createFrame⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created credential
      edPin mlPin keyId before previous createdResult createCall
  have createPin := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.create edPin mlPin keyId)) trivial before previous createdResult createCall).2.1
  rw [createdReply] at following
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at following
  obtain ⟨bundled, bundleCall, following⟩ := following
  obtain ⟨⟨raw, bundleReply⟩, bundleFrame⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle
    sharedTag hmac created credential before.beacons.length prior createdResult.1.2 present fresh createdResult.2 bundled bundleCall
  have bundlePin := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.bundle before.beacons.length)) trivial createdResult.1.2 createdResult.2 bundled bundleCall).2.1
  have actualBundle : ((.ok (some raw), bundled.1.2), bundled.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle before.beacons.length))).run createdResult.1.2).run createdResult.2) := by
    have same : ((.ok (some raw), bundled.1.2), bundled.2) = bundled := by rw [← bundleReply]
    exact same.symm ▸ bundleCall
  obtain ⟨owner, pending, oneTime, packet, found, phase, read, expectedPin, tuple⟩ :=
    bundle_fields sharedTag hmac created before.beacons.length prior createdResult.1.2 bundled.1.2 present
      createdResult.2 bundled.2 raw actualBundle
  obtain ⟨parsedPacket, identity, keys, decoded, identityRead, tupleRead, _length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published
      sharedTag hmac created credential before.beacons.length createdResult.1.2 bundled.1.2 createdResult.2 bundled.2 raw actualBundle
  have samePacket : parsedPacket = packet := Option.some.inj (decoded.symm.trans read)
  subst parsedPacket
  have consumed : bundled.1.2.server.consumed = [] :=
    (congrArg (fun fields => fields.2.2.1) bundleFrame).trans
      ((congrArg (fun fields => fields.2.2.1) createFrame).trans empty)
  rw [bundleReply] at following
  dsimp only at following
  rw [read] at following
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at following
  obtain ⟨accepted, acceptCall, built⟩ := following
  obtain ⟨_accepted, acceptedReply, _live, _pin, _binding⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields.operation (n := n) sharedTag hmac created credential
      packet identity keys identityRead tupleRead bundled.1.2 consumed bundled.2 accepted acceptCall
  have acceptPin := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.accept packet)) trivial bundled.1.2 bundled.2 accepted acceptCall).2.1
  let handle := bundled.1.2.server.sessions.length
  rw [acceptedReply] at built
  simp only [simulateQ_spec_query] at built
  have buildCall : ((.ok (some (1#u64, encoded)), result.1.2), result.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle (some payload)))).run accepted.1.2).run accepted.2) := by
    have same : ((.ok (some (1#u64, encoded)), result.1.2), result.2) = result := by rw [← reply]
    exact same.symm ▸ built
  obtain ⟨token, response, row, responseRead, responsePin, ephemeral, kem, extension⟩ :=
    build_fields sharedTag hmac created handle (some payload) 1#u64 encoded accepted.1.2 result.1.2 accepted.2 result.2 buildCall
  have acceptSuccess : ((.ok (some handle), accepted.1.2), accepted.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.accept packet))).run bundled.1.2).run bundled.2) := by
    have same : ((.ok (some handle), accepted.1.2), accepted.2) = accepted := by rw [← acceptedReply]
    exact same.symm ▸ acceptCall
  have receipt := accept_receipt sharedTag hmac created packet bundled.1.2 accepted.1.2 bundled.2 accepted.2
    handle token owner oneTime (cacheOf result.1.2) consumed row extension tuple acceptSuccess
  have ownersAfterAccept := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept sharedTag hmac
    created packet bundled.1.2 bundled.2 accepted acceptCall
  have ownersAfterBuild := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.build sharedTag hmac
    created handle (some payload) accepted.1.2 accepted.2 result built
  have identityEq : (RegistrationNativeWire.responsePacket response).public.identity_key = edPin :=
    responsePin.trans ((congrArg (fun pin : session.ServerAuthenticationPin => pin.binding.identity_public_key)
      (acceptPin.trans (bundlePin.trans createPin))).trans configuredPin)
  refine ⟨response, owner, pending, oneTime, token, bundled.1.2.server.pin, ?_, phase, responseRead, receipt,
    identityEq, ephemeral, kem, ?_⟩
  · rw [ownersAfterBuild, ownersAfterAccept]
    exact found
  · rw [expectedPin, pinEq, identityEq]

/-- The real Build response comes from its literal consumed Server token and matches the reached pending Beacon's expected identity. -/
theorem build_token (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some (created, result) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds)) :
    ∃ encoded response owner pending oneTime token pin cache,
      result.1.1.1 = some ⟨encoded, 1#u64⟩ ∧
      RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response) ∧
      result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent pending oneTime ∧
      Nonempty (RegistrationNativeMatchedServerInput.Receipt (n := n) (taggedSetup sharedTag hmac) checks wire route
        (taggedRepresentation sharedTag hmac) created owner oneTime token pin cache) ∧
      cacheOf result.1.2 ≤ cache ∧
      (RegistrationNativeWire.responsePacket response).public.identity_key =
        PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).joint.publicKeys created.seed).ed25519 ∧
      (RegistrationNativeWire.responsePacket response).public.ephemeral_key = token.agreement.pending.ephemeral_public_key ∧
      (RegistrationNativeWire.responsePacket response).public.kem_cipher_text = token.agreement.pending.kem_ciphertext ∧
      pending.control.expected_server_binding.identity_public_key = (RegistrationNativeWire.responsePacket response).public.identity_key := by
  unfold createdOutcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, started, continued⟩ := supported
  obtain ⟨initial, rfl, owned, owners, consumed, counter, matching, selected, found, vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨ordinary, called, returned⟩ := continued
  obtain ⟨createdEq, resultEq⟩ := Prod.mk.inj (Option.some.inj returned)
  subst created
  subst result
  have projected : ((ordinary.1.1.1, ordinary.1.2), ordinary.2) ∈ support
      (((simulateQ (implementation sharedTag hmac initial.created initial.credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P)
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId)))).run
            initial.state).run ()) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.ordinary sharedTag hmac initial.created initial.credential bounds .P
      (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state (),
      support_map]
    exact Set.mem_image_of_mem _ called
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.compiled, simulateQ_map, StateT.run_map, StateT.run_map,
    support_map] at projected
  obtain ⟨typed, typedCall, typedEq⟩ := projected
  have value : RegistrationNativeRawAdapter.responseOption typed.1.1 = ordinary.1.1.1 := congrArg (fun entry => entry.1.1) typedEq
  have state : typed.1.2 = ordinary.1.2 := congrArg (fun entry => entry.1.2) typedEq
  rw [owned] at typedCall
  obtain ⟨encoded, reply, _current, _peer, _server, _installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.success sharedTag hmac initial.created
      (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload_length
      initial.state consumed counter matching selected found vacant () typed typedCall
  obtain ⟨publicSeed, serverSeed⟩ := RegistrationNativeStartupIdentity.identity
    (taggedSetup sharedTag hmac) control ensureInit 0 0#u64 initial started
  have startupPin := (RegistrationNativeServerPinStartup.start_pin (taggedSetup sharedTag hmac) control ensureInit 0 0#u64 initial started).1
  have beaconPin : array 32#usize initial.public.identity.ed25519 =
      PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).joint.publicKeys initial.created.seed).ed25519 := by
    change array 32#usize initial.created.publicIdentity.ed25519 = _
    rw [publicSeed]
    rfl
  have pin : initial.state.server.pin.binding.identity_public_key = array 32#usize initial.public.identity.ed25519 := by
    rw [startupPin, beaconPin]
    exact serverSeed
  obtain ⟨response, owner, pending, oneTime, token, matchedPin, foundOwner, phase, read, receipt, identity, ephemeral, kem, expected⟩ :=
    typed_fields sharedTag hmac initial.created (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic
      initial.public.serverKeyId initial.state consumed pin () typed encoded reply typedCall
  rw [owners, List.length_nil, state] at foundOwner
  rw [state] at receipt
  refine ⟨encoded, response, owner, pending, oneTime, token, matchedPin, cacheOf ordinary.1.2, ?_, read, foundOwner, phase, receipt,
    le_refl _, identity.trans beaconPin, ephemeral, kem, expected⟩
  rw [← value, reply]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.createdOutcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.createdOutcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.created_outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.created_outcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.build_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.build_token

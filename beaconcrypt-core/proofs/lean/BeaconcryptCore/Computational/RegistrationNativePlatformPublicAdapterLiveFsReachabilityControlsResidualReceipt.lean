-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild
/-! A Build receipt of the honest fixture prefix that also records the facts the receive-ahead session needs about the Server pin and the installed peer. On every supported outcome of the actual registration prefix there is a Build receipt (the same structure the accepted Finish proofs use) such that: the pending Beacon's expected Server key ID is the created Server's metadata sender (the Beacon was created with the startup public Server key ID); the installed World Server's sender is that same ID (startup installs the imported Server, create, bundle and accept keep the World Server, and the Build keeps its sender); and the installed Server peer's metadata is the associated data of the receipt's initial key-schedule binding. The walk re-derives the private `FinishOpen.typed_pin_receipt` and `build_pin_receipt` from public definitions. Nothing here adds a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt (BuildReceipt build_receipt)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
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

local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control

/-- A Build receipt of the prefix together with the Server-pin and installed-peer facts of the session. -/
structure ExtReceipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (result : ((Option Response × Ledger) × Native) × Unit) where
  receipt : BuildReceipt (n := n) sharedTag hmac created result
  expected : receipt.pending.control.expected_server_binding.identity_key_id = created.server.server.metadata.sender
  sender : receipt.server.sender = created.server.server.metadata.sender
  associated : receipt.peer.metadata = receipt.initial.binding.associated_data

/-- The typed create, bundle, accept and Build walk of the prefix yields a Build receipt whose pending expected Server key ID is the created key ID, whose installed World Server keeps the starting World Server's sender, and whose installed peer metadata is the initial binding's associated data (re-derived from the private `FinishOpen.typed_pin_receipt`). -/
private theorem typed_ext_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native) (empty : before.server.consumed = []) (emptyOwners : before.beacons = [])
    (selected : PqxdhRecordLiftWorld.Server) (selectedFound : before.server.world.world.1.server = some selected)
    (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (encoded : Pqxdh.Bytes) (reply : result.1.1 = .ok (some (1#u64, encoded)))
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program edPin mlPin keyId
        RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)).run before).run previous))
    (ledger : Ledger)
    (existing : BuildReceipt (n := n) sharedTag hmac created (((some ⟨encoded, 1#u64⟩, ledger), result.1.2), result.2)) :
    ∃ receipt : BuildReceipt (n := n) sharedTag hmac created (((some ⟨encoded, 1#u64⟩, ledger), result.1.2), result.2),
      receipt.pending.control.expected_server_binding.identity_key_id = keyId ∧
      receipt.server.sender = selected.sender ∧
      receipt.peer.metadata = receipt.initial.binding.associated_data := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, createCall, following⟩ := supported
  obtain ⟨prior, createdReply, present, fresh, createPin, _publicKey, createFrame⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created credential
      edPin mlPin keyId before previous createdResult createCall
  have createWorld := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.create edPin mlPin keyId)) trivial before previous createdResult createCall).2.2
  rw [createdReply] at following
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at following
  obtain ⟨bundled, bundleCall, following⟩ := following
  have bundleWorld := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.bundle before.beacons.length)) trivial createdResult.1.2 createdResult.2 bundled bundleCall).2.2
  obtain ⟨⟨raw, bundleReply⟩, bundleFrame⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle
    sharedTag hmac created credential before.beacons.length prior createdResult.1.2 present fresh createdResult.2 bundled bundleCall
  have actualBundle : ((.ok (some raw), bundled.1.2), bundled.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle before.beacons.length))).run createdResult.1.2).run createdResult.2) := by
    have same : ((.ok (some raw), bundled.1.2), bundled.2) = bundled := by rw [← bundleReply]
    exact same.symm ▸ bundleCall
  obtain ⟨owner, pending, oneTime, packet, found, phase, read, expectedPin, tuple⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.bundle_fields sharedTag hmac created before.beacons.length prior createdResult.1.2 bundled.1.2 present
      createdResult.2 bundled.2 raw actualBundle
  obtain ⟨sameOwner, samePending, sameOneTime, samePacket, sameFound, samePhase, sameRead, rawFields⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.bundle_init_fields
      sharedTag hmac created before.beacons.length createdResult.1.2 bundled.1.2 createdResult.2 bundled.2 raw actualBundle
  have ownerEq : sameOwner = owner := Option.some.inj (sameFound.symm.trans found)
  subst sameOwner
  have pendingEq : samePending = pending := (RegistrationNativeBeaconFrontend.Phase.initSent.inj (samePhase.symm.trans phase)).1
  have packetEq : samePacket = packet := Option.some.inj (sameRead.symm.trans read)
  subst samePacket
  rw [pendingEq] at rawFields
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
  let handle := bundled.1.2.server.sessions.length
  rw [acceptedReply] at built
  simp only [simulateQ_spec_query] at built
  have buildCall : ((.ok (some (1#u64, encoded)), result.1.2), result.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)))).run accepted.1.2).run accepted.2) := by
    have same : ((.ok (some (1#u64, encoded)), result.1.2), result.2) = result := by rw [← reply]
    exact same.symm ▸ built
  obtain ⟨sourceReceipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.source_receipt
    sharedTag hmac created handle (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
      1#u64 encoded accepted.1.2 result.1.2 accepted.2 result.2 buildCall
  obtain ⟨_token, _response, _row, _responseRead, _responsePin, _ephemeral, _kem, extension⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.build_fields sharedTag hmac created handle
      (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) 1#u64 encoded
      accepted.1.2 result.1.2 accepted.2 result.2 buildCall
  have acceptSuccess : ((.ok (some handle), accepted.1.2), accepted.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.accept packet))).run bundled.1.2).run bundled.2) := by
    have same : ((.ok (some handle), accepted.1.2), accepted.2) = accepted := by rw [← acceptedReply]
    exact same.symm ▸ acceptCall
  have receipt := RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.accept_receipt sharedTag hmac created packet bundled.1.2 accepted.1.2 bundled.2 accepted.2
    handle sourceReceipt.cut.token owner oneTime (RegistrationNativeWorldCache.cache result.1.2) consumed sourceReceipt.row extension tuple acceptSuccess
  have ownersAfterAccept := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept sharedTag hmac
    created packet bundled.1.2 bundled.2 accepted acceptCall
  have ownersAfterBuild := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.build sharedTag hmac
    created handle (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) accepted.1.2 accepted.2 result built
  have initFields := (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.accept_init_fields
    sharedTag hmac created packet bundled.1.2 accepted.1.2 bundled.2 accepted.2 handle sourceReceipt.cut.token
      consumed sourceReceipt.row acceptSuccess).trans rawFields
  have origin := RegistrationAd.server_ad_origin sourceReceipt.cut.current.control sourceReceipt.cut.pinned
    (if sourceReceipt.cut.occupied then .Occupied else .Available) sourceReceipt.cut.token.agreement
    sourceReceipt.cut.plaintext sourceReceipt.cut.pendingAd sourceReceipt.selected
  have pendingFields := (congrArg (fun binding : session.RegistrationBinding => binding.init_fields) origin.2.1).trans initFields
  have acceptFrame := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.accept packet)) trivial bundled.1.2 bundled.2 accepted acceptCall
  have acceptPin := acceptFrame.2.1
  have pinned := sourceReceipt.cut.pinCalled
  rw [RegistrationNativePlatformSourceBuild.pin_exact] at pinned
  simp only [StateT.run_pure, mem_support_pure_iff] at pinned
  have pinnedEq : sourceReceipt.cut.pinned = sourceReceipt.cut.current.pin := by
    simpa only [RustM.ok.injEq, Option.some.injEq] using congrArg (fun result => result.1.1) pinned
  have taken := sourceReceipt.cut.tokenTaken
  simp only [RegistrationServerSdkSource.take, sourceReceipt.row, Prod.mk.injEq] at taken
  have currentPin : sourceReceipt.cut.current.pin = accepted.1.2.server.pin :=
    (congrArg RegistrationServerFrontendCompiler.State.pin taken.2).symm
  have pinEq := pinnedEq.trans (currentPin.trans acceptPin)
  have actualFound : result.1.2.beacons[0]? = some owner := by
    rw [ownersAfterBuild, ownersAfterAccept]
    simpa only [emptyOwners, List.length_nil] using found
  have ownerSame : existing.owner = owner := Option.some.inj (existing.found.symm.trans actualFound)
  have ready : PqxdhRecordLiftWorld.BeaconReady result.1.2.server.world.world.1 owner.worldOwner := by
    rw [← ownerSame]
    exact existing.ready
  have buildStart : accepted.1.2.server.world.world.1.server = some selected :=
    acceptFrame.2.2.trans (bundleWorld.trans (createWorld.trans selectedFound))
  obtain ⟨serverSender, peerMetadata⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.source_server
    sharedTag hmac handle (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
    1#u64 encoded accepted.1.2 result.1.2 accepted.2 result.2 sourceReceipt selected buildStart
  let strengthened : BuildReceipt (n := n) sharedTag hmac created
      (((some ⟨encoded, 1#u64⟩, ledger), result.1.2), result.2) := {
    encoded := encoded, response := sourceReceipt.response, owner := owner, pending := pending,
    oneTime := oneTime, token := sourceReceipt.cut.token, current := sourceReceipt.cut.current.control,
    pin := sourceReceipt.cut.pinned, availability := if sourceReceipt.cut.occupied then .Occupied else .Available,
    application := sourceReceipt.cut.plaintext, initial := sourceReceipt.cut.initial, hashed := sourceReceipt.hashed,
    beforeRecord := (sourceReceipt.cut.reserved.world, sourceReceipt.cut.reservePlatform),
    afterRecord := (sourceReceipt.current, sourceReceipt.platform), pendingAd := sourceReceipt.cut.pendingAd,
    adDigest := sourceReceipt.digest, server := sourceReceipt.server, peer := sourceReceipt.storedPeer,
    reply := rfl, decoded := sourceReceipt.decoded, found := actualFound, phase := phase, initFields := initFields,
    started := ⟨sourceReceipt.cut.pendingAd, RegistrationAuthenticationShared.digestArray sourceReceipt.digest, sourceReceipt.selected, sourceReceipt.resumed⟩,
    fields := sourceReceipt.fields, trace := sourceReceipt.trace, adResumed := sourceReceipt.resumed,
    adCached := sourceReceipt.cached, recordCache := sourceReceipt.cacheExtension, pendingFields := pendingFields,
    adStarted := sourceReceipt.selected, payload := (Option.some.inj sourceReceipt.cut.applicationSome).symm,
    matched := by simpa only [pinEq] using receipt, ready := ready, installed := sourceReceipt.installed,
    peerFound := sourceReceipt.peerFound, kernel := sourceReceipt.kernel }
  refine ⟨strengthened, ?_, ?_, ?_⟩
  · change pending.control.expected_server_binding.identity_key_id = keyId
    exact (congrArg pqxdh.ServerBinding.identity_key_id expectedPin).trans (congrArg pqxdh.ServerBinding.identity_key_id createPin)
  · change sourceReceipt.server.sender = selected.sender
    exact serverSender
  · change sourceReceipt.storedPeer.metadata = sourceReceipt.cut.initial.binding.associated_data
    exact peerMetadata

/-- Every supported outcome of the actual registration prefix has an extended Build receipt (re-derived from the private `FinishOpen.build_pin_receipt`). -/
theorem build_ext_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some (created, result) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds)) :
    Nonempty (ExtReceipt sharedTag hmac created result) := by
  obtain ⟨existing⟩ := build_receipt sharedTag hmac bounds created result supported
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
  have publicEq : some (⟨encoded, 1#u64⟩ : Response) = ordinary.1.1.1 := by
    rw [← value, reply]
    rfl
  have platform := congrArg (fun entry => entry.2) typedEq
  have exactResult : (((some (⟨encoded, 1#u64⟩ : Response), ordinary.1.1.2), typed.1.2), typed.2) = ordinary := by
    apply Prod.ext
    · apply Prod.ext
      · exact Prod.ext publicEq rfl
      · exact state
    · exact platform
  have imported := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.start_server
    (taggedSetup sharedTag hmac) control ensureInit 0 0#u64 initial started
  obtain ⟨receipt, expected, sender, associated⟩ := typed_ext_receipt sharedTag hmac initial.created
    (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId
    initial.state consumed owners (PqxdhRecordLiftWorld.importedServer initial.created) imported () typed encoded reply typedCall
    ordinary.1.1.2 (exactResult.symm ▸ existing)
  exact exactResult ▸ ⟨⟨receipt, expected, sender, associated⟩⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt.ExtReceipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt.ExtReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt.build_ext_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualReceipt.build_ext_receipt

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux
import BeaconcryptCore.Computational.RegistrationNativeFinishLifetime
import BeaconcryptCore.Computational.RegistrationNativeServerPinStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformSdkServerFrame
import BeaconcryptCore.Computational.RegistrationNativeBeaconAgreementInputReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement
import BeaconcryptCore.Computational.RegistrationNativeStagedRootOrFailure
import BeaconcryptCore.PanicFreedom.RegistrationPublication

/-! The literal honest registration prefix completes its actual typed Finish callback, opens its first record, and installs complementary consumed Beacon and Server kernels. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes created_outcomes build_token)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement (beacon_agreed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration (outcomes prefix_reached)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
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
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
local notation "Owners" => RegistrationNativeBeaconFrontend.State control
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control


open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt (BuildReceipt build_receipt)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux

def Success (after : ((RustM (Option Pqxdh.Bytes) × Native) × Unit)) : Prop :=
  ∃ application owner established server peer shell beaconKernel,
    after.1.1 = .ok (some application) ∧
    after.1.2.beacons[0]? = some owner ∧ owner.phase = .established established ∧
    established.binding.assigned_key_id = 1#u64 ∧
    after.1.2.server.world.world.1.server = some server ∧
    server.records.server.peers 1#u64 = some peer ∧
    after.1.2.server.world.world.1.owners[owner.worldOwner]? = some (.established shell beaconKernel) ∧
    shell.identityKeyId = 1#u64 ∧
    beaconKernel.refined.send_chain = peer.kernel.refined.receive_chain ∧
    beaconKernel.refined.receive_chain = peer.kernel.refined.send_chain ∧
    beaconKernel.refined.control.send_sequence = 0#u64 ∧
    beaconKernel.refined.control.receive_sequence = 1#u64 ∧
    peer.kernel.refined.control.send_sequence = 1#u64 ∧
    peer.kernel.refined.control.receive_sequence = 0#u64

def FinishCallbackClaim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) : Prop :=
  ∀ created before, some (created, before) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds) →
    ∀ response, before.1.1.1 = some response →
      ∀ after ∈ support (((implementation sharedTag hmac created credential
        (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized)))).run before.1.2).run before.2),
        Success after
private theorem prefix_generated (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some result ∈ support (outcomes (n := n) sharedTag hmac bounds)) :
    RegistrationNativeKemBirthPool.Generated (taggedSetup sharedTag hmac).baseImpl (taggedSetup sharedTag hmac).kem result.1.2.pool := by
  unfold outcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, started, continued⟩ := supported
  obtain ⟨initial, rfl, _owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨ordinary, called, returned⟩ := continued
  have returnedResult : result = ordinary := Option.some.inj returned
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
  have state : typed.1.2 = ordinary.1.2 := congrArg (fun entry => entry.1.2) typedEq
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.initialized
    (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire route (taggedRepresentation sharedTag hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.allocateJoin)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveRegistration
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePeer
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased
    (RegistrationNativePlatformConcreteSource.helper RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets)
    ensureInit 0 0#u64 initial started
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program
      (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload)
    typed.1.2 () typed.2 typed.1.1 typedCall
  rw [← state]
  exact maintained.1.1.1


private structure PinReceipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (result : ((Option Response × Ledger) × Native) × Unit) where
  receipt : BuildReceipt (n := n) sharedTag hmac created result
  pinId : receipt.pin.binding.identity_key_id = receipt.pending.control.expected_server_binding.identity_key_id
  assigned : receipt.initial.candidate.key_id = 1#u64

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
private theorem typed_pin_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native) (empty : before.server.consumed = []) (emptyOwners : before.beacons = [])
    (counter : before.server.control = ⟨0#u64⟩)
    (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (encoded : Pqxdh.Bytes) (reply : result.1.1 = .ok (some (1#u64, encoded)))
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program edPin mlPin keyId
        RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)).run before).run previous))
    (ledger : Ledger)
    (existing : BuildReceipt (n := n) sharedTag hmac created (((some ⟨encoded, 1#u64⟩, ledger), result.1.2), result.2))
    (pinMatches : before.server.pin.binding.identity_key_id = keyId) :
    Nonempty (PinReceipt sharedTag hmac created (((some ⟨encoded, 1#u64⟩, ledger), result.1.2), result.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, createCall, following⟩ := supported
  obtain ⟨prior, createdReply, present, fresh, createPin, _publicKey, createFrame⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created credential
      edPin mlPin keyId before previous createdResult createCall
  rw [createdReply] at following
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at following
  obtain ⟨bundled, bundleCall, following⟩ := following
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
  have acceptPin := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.accept packet)) trivial bundled.1.2 bundled.2 accepted acceptCall).2.1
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
  have pinMatchesExpected : sourceReceipt.cut.pinned.binding.identity_key_id =
      pending.control.expected_server_binding.identity_key_id := by
    have serverPin : bundled.1.2.server.pin = before.server.pin :=
      (congrArg (fun fields => fields.2.1) bundleFrame).trans
        (congrArg (fun fields => fields.2.1) createFrame)
    calc
      _ = bundled.1.2.server.pin.binding.identity_key_id := congrArg (fun pin : session.ServerAuthenticationPin => pin.binding.identity_key_id) pinEq
      _ = before.server.pin.binding.identity_key_id := congrArg (fun pin : session.ServerAuthenticationPin => pin.binding.identity_key_id) serverPin
      _ = keyId := pinMatches
      _ = prior.pin.binding.identity_key_id := (congrArg pqxdh.ServerBinding.identity_key_id createPin).symm
      _ = pending.control.expected_server_binding.identity_key_id := (congrArg pqxdh.ServerBinding.identity_key_id expectedPin).symm
  have initialAssigned : sourceReceipt.cut.initial.candidate.key_id = 1#u64 := by
    have acceptedControl := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
      (.inr (.accept packet)) trivial bundled.1.2 bundled.2 accepted acceptCall).1
    have currentControl : sourceReceipt.cut.current.control = accepted.1.2.server.control :=
      (congrArg RegistrationServerFrontendCompiler.State.control taken.2).symm
    have controlZero : sourceReceipt.cut.current.control = ⟨0#u64⟩ := currentControl.trans (acceptedControl.trans
      ((congrArg (fun fields => fields.1) bundleFrame).trans ((congrArg (fun fields => fields.1) createFrame).trans counter)))
    obtain ⟨_digest, _completed, _complete, _binding, _consistent, prepared⟩ := RegistrationAd.server_admission_binding
      sourceReceipt.cut.current.control sourceReceipt.cut.pinned
      (if sourceReceipt.cut.occupied then .Occupied else .Available) sourceReceipt.cut.token.agreement
      sourceReceipt.cut.plaintext sourceReceipt.cut.initial
      ⟨sourceReceipt.cut.pendingAd, RegistrationAuthenticationShared.digestArray sourceReceipt.digest, sourceReceipt.selected, sourceReceipt.resumed⟩
    have next := (PeerOwnership.prepared_candidate_allocation _ _ _ _ _ prepared).2.2
    rw [controlZero] at next
    exact core.result.Result.Ok.inj (RustM.ok.inj (next.symm.trans (by rfl)))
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
  refine ⟨⟨strengthened, ?_, ?_⟩⟩
  · change sourceReceipt.cut.pinned.binding.identity_key_id = pending.control.expected_server_binding.identity_key_id
    exact pinMatchesExpected
  · change sourceReceipt.cut.initial.candidate.key_id = 1#u64
    exact initialAssigned

private theorem build_pin_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some (created, result) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds)) :
    Nonempty (PinReceipt sharedTag hmac created result) := by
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
  have pinStart := RegistrationNativeServerPinStartup.start_pin (taggedSetup sharedTag hmac) control ensureInit 0 0#u64 initial started
  have pinMatches : initial.state.server.pin.binding.identity_key_id = initial.public.serverKeyId := by
    exact congrArg pqxdh.ServerBinding.identity_key_id pinStart.1
  obtain ⟨receipt⟩ := typed_pin_receipt sharedTag hmac initial.created
    (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId
    initial.state consumed owners counter () typed encoded reply typedCall ordinary.1.1.2
    (exactResult.symm ▸ existing) pinMatches
  exact exactResult ▸ ⟨receipt⟩

private theorem prefix_facts (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some (created, result) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds))
    (receipt : BuildReceipt sharedTag hmac created result) :
    receipt.pending.control.expected_server_binding = receipt.pending.binding.server_pin.binding ∧
      receipt.owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).dh.publicKey receipt.owner.prekeyScalar) ∧
      (∃ pair, result.1.2.pool.keys[receipt.owner.kemHandle]? = some pair ∧ pair.1 = receipt.owner.kemPublic) ∧
      (RegistrationNativeWire.responsePacket receipt.response).public.identity_key =
        PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).joint.publicKeys created.seed).ed25519 ∧
      receipt.pending.control.expected_server_binding.identity_public_key = (RegistrationNativeWire.responsePacket receipt.response).public.identity_key ∧
      (RegistrationNativeWire.responsePacket receipt.response).public.ephemeral_key = receipt.token.agreement.pending.ephemeral_public_key ∧
      (RegistrationNativeWire.responsePacket receipt.response).public.kem_cipher_text = receipt.token.agreement.pending.kem_ciphertext := by
  have ordinary : some result ∈ support (outcomes (n := n) sharedTag hmac bounds) := by
    rw [← created_outcomes, support_map]
    exact ⟨some (created, result), supported, rfl⟩
  obtain ⟨reached, returned, _peer, owner, pending, oneTime, pair, found, phase, coherent, prekey, row, publicKey⟩ :=
    prefix_reached sharedTag hmac bounds (some result) ordinary
  have resultEq : reached = result := (Option.some.inj returned).symm
  subst reached
  have ownerEq : owner = receipt.owner := Option.some.inj (found.symm.trans receipt.found)
  subst owner
  have phaseEq := RegistrationNativeBeaconFrontend.Phase.initSent.inj (phase.symm.trans receipt.phase)
  rcases phaseEq with ⟨rfl, rfl⟩
  obtain ⟨encoded, response, owner, pending, oneTime, _token, _pin, _cache, reply, decoded, found, phase,
    _matched, _extension, identity, _ephemeral, _kem, expected⟩ := build_token sharedTag hmac bounds created result supported
  have encodedEq : encoded = receipt.encoded := congrArg PqxdhServerRegistrationPublication.Response.serialized
    (Option.some.inj (reply.symm.trans receipt.reply))
  subst encoded
  have packetEq := Option.some.inj (decoded.symm.trans receipt.decoded)
  have ownerEq : owner = receipt.owner := Option.some.inj (found.symm.trans receipt.found)
  subst owner
  have phaseEq := RegistrationNativeBeaconFrontend.Phase.initSent.inj (phase.symm.trans receipt.phase)
  rcases phaseEq with ⟨rfl, rfl⟩
  obtain ⟨_digest, _binding, _completed, _same, _consistent, prepared⟩ := RegistrationAd.server_admission_binding
    receipt.current receipt.pin receipt.availability receipt.token.agreement receipt.application receipt.initial receipt.started
  obtain ⟨_beacon, _server, _sender, ephemeral, kem⟩ := RegistrationAd.server_prepare_fields receipt.current
    receipt.token.agreement.pending receipt.pin.binding receipt.availability receipt.initial.candidate prepared
  have candidate := (RegistrationNativeServerContents.path_contents receipt.initial receipt.hashed receipt.trace.path).2.1
  refine ⟨coherent, prekey, ⟨pair, row, publicKey⟩, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun packet : registration.ResponsePacket => packet.public.identity_key) packetEq).symm.trans identity
  · exact expected.trans (congrArg (fun packet : registration.ResponsePacket => packet.public.identity_key) packetEq)
  · exact receipt.fields.2.1.trans ((congrArg pqxdh.ServerRegistrationCandidate.ephemeral_public_key candidate).trans ephemeral)
  · exact receipt.fields.2.2.1.trans ((congrArg pqxdh.ServerRegistrationCandidate.kem_ciphertext candidate).trans kem)

private theorem lower_keys {A : Type} (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (work : RegistrationNativeBeaconFrontend.M n Unit control RegistrationServerRoleBackend.State A)
    (bounded : RegistrationNativeKemBeaconFootprint.Bounded .create 0 work)
    (before after : RegistrationNativeMldsaShared.Local n Unit control) (reply : A)
    (supported : (reply, after) ∈ support
      ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created work).run before)) :
    after.2.2.pool.keys = before.2.2.pool.keys := by
  simp only [RegistrationNativeMldsaShared.lower, StateT.run, support_map] at supported
  obtain ⟨inner, called, same⟩ := supported
  have keys := RegistrationNativeKemPoolFrame.program_keys (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
    ((work.run before.1).run before.2.1) (bounded before.1 before.2.1) before.2.2 inner called
  exact (congrArg (fun result => result.2.2.2.pool.keys) same).symm.trans keys

private noncomputable def direct (sharedTag : RootOutput) (hmac : HmacSha512)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RegistrationNativeBeaconFrontend.M n Unit control RegistrationServerRoleBackend.State
      (RustM RegistrationNativeFinishFactor.Ending) := do
  let authenticated ← simulateQ (RegistrationNativeBeaconFrontend.authentication (taggedSetup sharedTag hmac) control)
    (RegistrationResponseExecutor.begin pending (.Some packet))
  match authenticated with
  | .ok (.Ok accepted) => RegistrationNativeFinishFactor.Ending.ofResult <$> (do
    let agreed ← simulateQ (RegistrationNativeBeaconFrontend.agreement (taggedSetup sharedTag hmac) owner oneTime)
      (RegistrationAgreementExecutor.beacon accepted)
    match agreed with
    | .ok (.BeaconComplete capability) =>
      RegistrationNativeFinishFactor.collapse <$> simulateQ (RegistrationNativeBeaconFrontend.record (taggedSetup sharedTag hmac) wire)
        (RegistrationBeaconRecordExecutor.begin capability)
    | .fail error => pure (.fail error)
    | .div => pure .div
    | .ok _ => pure (.ok none))
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err (.Rejected _)) => pure (.ok .rejected)
  | .ok (.Err (.Aborted _)) => pure (.ok (.finished none))

private theorem lift_map {A B : Type} (change : A → B)
    (work : RegistrationNativeBeaconPhaseCommutation.Lower n Unit RegistrationServerRoleBackend.State A) :
    RegistrationNativeBeaconPhaseCommutation.lift (source := control) (change <$> work) =
      change <$> RegistrationNativeBeaconPhaseCommutation.lift (source := control) work := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, RegistrationNativeBeaconPhaseCommutation.lift_bind]
  congr 1

private theorem body_direct (sharedTag : RootOutput) (hmac : HmacSha512)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RegistrationNativeBeaconPhaseCommutation.lift
      (RegistrationNativeFinishFactor.body (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        (taggedSetup sharedTag hmac) wire pending (.Some packet) owner oneTime) =
      direct sharedTag hmac pending packet owner oneTime := by
  have authentication := funext (RegistrationNativeBeaconPhaseCommutation.authentication_lift
    (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (source := control) (taggedSetup sharedTag hmac))
  have agreement := funext (RegistrationNativeBeaconPhaseCommutation.agreement_lift
    (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (taggedSetup sharedTag hmac) owner oneTime)
  have record := funext (RegistrationNativeBeaconPhaseCommutation.record_lift
    (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (source := control) (taggedSetup sharedTag hmac) wire)
  simp only [RegistrationNativeFinishFactor.body, RegistrationNativeBeaconPhaseCommutation.lift_bind,
    ← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← authentication, direct]
  congr 1
  funext authenticated
  cases authenticated with
  | fail error | div => simp only [RegistrationNativeFinishFactor.afterAuthentication, RegistrationNativeBeaconPhaseCommutation.lift_pure]
  | ok result => cases result with
    | Err failure =>
      cases failure <;> simp only [RegistrationNativeFinishFactor.afterAuthentication, RegistrationNativeBeaconPhaseCommutation.lift_pure]
    | Ok accepted =>
      simp only [RegistrationNativeFinishFactor.afterAuthentication]
      rw [lift_map]
      congr 1
      simp only [RegistrationNativeFinishFactor.accepted,
        RegistrationNativeBeaconPhaseCommutation.lift_bind, ← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← agreement]
      congr 1
      funext agreed
      cases agreed with
      | fail error | div => simp only [RegistrationNativeFinishFactor.afterAgreement, RegistrationNativeBeaconPhaseCommutation.lift_pure]
      | ok phase =>
        cases phase <;> simp only [RegistrationNativeFinishFactor.afterAgreement, RegistrationNativeBeaconPhaseCommutation.lift_pure]
        simp only [map_eq_bind_pure_comp, RegistrationNativeBeaconPhaseCommutation.lift_bind,
          ← RegistrationNativeBeaconPhaseCommutation.simulate_lift, ← record, Function.comp_apply, RegistrationNativeBeaconPhaseCommutation.lift_pure]
        rfl

private theorem authentication_shape (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (before after : RegistrationNativeMldsaShared.Local n Unit control)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (supported : (reply, after) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created
      (simulateQ (RegistrationNativeBeaconFrontend.authentication (taggedSetup sharedTag hmac) control)
        (RegistrationResponseExecutor.begin pending (.Some packet)))).run before)) :
    ∃ digest, reply = .ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet digest)) := by
  simp only [RegistrationNativeMldsaShared.lower, StateT.run, support_map] at supported
  obtain ⟨raw, called, same⟩ := supported
  have original : raw.1 ∈ support
      (((simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
        (taggedSetup sharedTag hmac) control) (RegistrationResponseExecutor.begin pending (.Some packet))).run before.1).run before.2.1) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created control) _ before.2.2
    rw [StateT.run'_eq, support_map]
    exact ⟨raw, called, rfl⟩
  obtain ⟨request, adRequest, exactProgram⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.program
      (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (taggedSetup sharedTag hmac) pending packet
  rw [exactProgram] at original
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at original
  obtain ⟨middle, _hashed, last, _adHashed, normal⟩ := original
  exact ⟨last.1.1, (congrArg (fun value => value.1) same).symm.trans
    (congrArg (fun value => value.1.1) normal)⟩

private theorem agreement_root (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt (n := n) sharedTag hmac created reached)
    (generated : RegistrationNativeKemBirthPool.Generated (taggedSetup sharedTag hmac).baseImpl
      (taggedSetup sharedTag hmac).kem reached.1.2.pool)
    (prekey : receipt.owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).dh.publicKey receipt.owner.prekeyScalar))
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (row : reached.1.2.pool.keys[receipt.owner.kemHandle]? = some pair) (publicKey : pair.1 = receipt.owner.kemPublic)
    (authenticated : registration.AuthenticatedResponse)
    (coherent : authenticated.control.expected_server_binding = authenticated.binding.server_pin.binding)
    (identity : authenticated.packet.public.identity_key = PqxdhRootTableInitialization.rootArray ((taggedSetup sharedTag hmac).joint.publicKeys created.seed).ed25519)
    (ephemeral : authenticated.packet.public.ephemeral_key = receipt.token.agreement.pending.ephemeral_public_key)
    (kem : authenticated.packet.public.kem_cipher_text = receipt.token.agreement.pending.kem_ciphertext)
    (expected : authenticated.control.expected_server_binding.identity_public_key = authenticated.packet.public.identity_key)
    (before after : RegistrationNativeMldsaShared.Local n Unit control) (reply : RustM agreement.AgreementEffect)
    (rows : before.2.2.pool.keys = reached.1.2.pool.keys)
    (supported : (reply, after) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created
      (simulateQ (RegistrationNativeBeaconFrontend.agreement (taggedSetup sharedTag hmac) receipt.owner receipt.oneTime)
        (RegistrationAgreementExecutor.beacon authenticated))).run before)) :
    ∃ capability, reply = .ok (.BeaconComplete capability) ∧
      capability.root.bytes = receipt.token.agreement.root.bytes ∧ capability.binding = authenticated.binding ∧
      capability.application_ciphertext = authenticated.packet.application ∧
      capability.candidate.server_binding = authenticated.control.expected_server_binding ∧
      capability.candidate.assigned_key_id = authenticated.packet.public.key_id := by
  have original := supported
  simp only [RegistrationNativeMldsaShared.lower, StateT.run, support_map] at original
  obtain ⟨raw, called, same⟩ := original
  have present : before.2.2.pool.keys[receipt.owner.kemHandle]? = some pair := by rw [rows]; exact row
  obtain ⟨capability, completed, _finished, _owners, _keys⟩ := beacon_agreed sharedTag hmac created
    receipt.owner receipt.oneTime before.1 before.2.1 before.2.2 pair present authenticated coherent expected raw called
  have replyEq : reply = .ok (.BeaconComplete capability) :=
    (congrArg (fun result => result.1) same).symm.trans completed
  have lowered : (.ok (.BeaconComplete capability), after) ∈ support
      ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (simulateQ (RegistrationNativeBeaconFrontend.agreement (taggedSetup sharedTag hmac) receipt.owner receipt.oneTime)
          (RegistrationAgreementExecutor.beacon authenticated))).run before) := by rw [← replyEq]; exact supported
  have generatedNow : RegistrationNativeKemBirthPool.Generated (taggedSetup sharedTag hmac).baseImpl
      (taggedSetup sharedTag hmac).kem before.2.2.pool := by
    intro key found
    rw [rows] at found
    exact generated key found
  obtain ⟨matched⟩ := receipt.matched
  have compared := RegistrationNativeStagedRootOrFailure.root (taggedSetup sharedTag hmac) checks wire route
    (taggedRepresentation sharedTag hmac) created receipt.owner receipt.oneTime receipt.token receipt.pin
    (RegistrationNativeWorldCache.cache reached.1.2) matched authenticated coherent capability before after lowered
    generatedNow ⟨pair, present, publicKey⟩ prekey identity ephemeral kem
  have sameRoot : capability.root.bytes = receipt.token.agreement.root.bytes := by
    rcases compared with same | ⟨input, _state, _collected, failure⟩
    · exact same.symm
    · exact (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement.no_recipient_failure
        sharedTag hmac before.2.2.pool receipt.owner.kemHandle matched.root.collected input failure).elim
  obtain ⟨input, _atRoot, original, _collected, fields, prepared, literal, _after⟩ :=
    RegistrationNativeBeaconAgreementInputReceipt.local_cut (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created receipt.owner receipt.oneTime authenticated coherent capability before after lowered
  have shape := PqxdhSurface.beacon_prepare_finish_success_shape authenticated.control input.finishInputs original prepared
  refine ⟨capability, replyEq, sameRoot, ?_, ?_, ?_, ?_⟩
  · exact congrArg agreement.BeaconAgreement.binding literal
  · exact congrArg agreement.BeaconAgreement.application_ciphertext literal
  · simpa only [literal] using shape.2.1
  · simpa only [literal] using shape.2.2.1.trans fields.2.2.2.2

private theorem lower_map {A B : Type} (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (f : A → B) (work : RegistrationNativeBeaconFrontend.M n Unit control RegistrationServerRoleBackend.State A) :
    RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created (f <$> work) =
      f <$> RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created work := by
  simp only [map_eq_bind_pure_comp, RegistrationNativeResponseAuthentication.lower_bind,
    Function.comp_apply, RegistrationNativeResponseAuthentication.lower_pure]
  rfl

private theorem direct_success (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (reached : ((Option Response × Ledger) × Native) × Unit)
    (prefixSupported : some (created, reached) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds))
    (chosen : PinReceipt sharedTag hmac created reached)
    (before after : RegistrationNativeMldsaShared.Local n Unit control)
    (rows : before.2.2.pool.keys = reached.1.2.pool.keys)
    (extension : RegistrationNativeWorldCache.cache reached.1.2 ≤ (RegistrationNativeMldsaShared.project before).2)
    (reply : RustM RegistrationNativeFinishFactor.Ending)
    (supported : (reply, after) ∈ support ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created (direct sharedTag hmac chosen.receipt.pending
        (RegistrationNativeWire.responsePacket chosen.receipt.response) chosen.receipt.owner chosen.receipt.oneTime)).run before)) :
    ∃ completed, reply = .ok (.finished (some completed)) ∧ completed.binding.assigned_key_id = 1#u64 ∧
      completed.kernel = PqxdhRecordLiftWorld.kernel .beacon
        (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
          (RegistrationBoundSource.rootValue chosen.receipt.token.agreement.root.bytes)).1,
          (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
            (RegistrationBoundSource.rootValue chosen.receipt.token.agreement.root.bytes)).2) := by
  let receipt := chosen.receipt
  have ordinary : some reached ∈ support (outcomes (n := n) sharedTag hmac bounds) := by
    rw [← created_outcomes, support_map]
    exact ⟨some (created, reached), prefixSupported, rfl⟩
  have generated := prefix_generated sharedTag hmac bounds reached ordinary
  obtain ⟨coherent, prekey, ⟨pair, row, publicKey⟩, identity, expected, ephemeral, kem⟩ :=
    prefix_facts sharedTag hmac bounds created reached prefixSupported receipt
  unfold direct at supported
  rw [RegistrationNativeResponseAuthentication.lower_bind] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨authReply, authenticatedAt⟩, authCalled, following⟩ := supported
  obtain ⟨digest, authEq⟩ := authentication_shape sharedTag hmac created receipt.pending
    (RegistrationNativeWire.responsePacket receipt.response) before authenticatedAt authReply authCalled
  have authenticated := authCalled
  rw [authEq] at authenticated following
  rw [lower_map] at following
  simp only [StateT.run_map, support_map] at following
  obtain ⟨⟨endingInner, endingAt⟩, endingCalled, endingSame⟩ := following
  have endingReply : reply = RegistrationNativeFinishFactor.Ending.ofResult endingInner := (congrArg Prod.fst endingSame).symm
  have endingState : endingAt = after := congrArg Prod.snd endingSame
  rw [endingState] at endingCalled
  have following := endingCalled
  have authGrowth := RegistrationNativePlatformAdAgreement.lower_cache (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created _ before authenticatedAt _ authCalled
  have sameAd := ad_agreement sharedTag hmac created reached receipt before authenticatedAt _ authenticated (extension.trans authGrowth)
  have sameRows := lower_keys sharedTag hmac created _
    (RegistrationNativeKemBeaconFootprint.simulate_zero RegistrationAuthenticationExecutor.Spec .create _
      (RegistrationNativeKemBeaconFootprint.authentication_quiet (taggedSetup sharedTag hmac) .create) _)
    before authenticatedAt authReply authCalled
  rw [RegistrationNativeResponseAuthentication.lower_bind] at following
  simp only [StateT.run_bind, mem_support_bind_iff] at following
  obtain ⟨⟨agreeReply, agreedAt⟩, agreeCalled, remaining⟩ := following
  have acceptedCoherent := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.accepted_coherent
    receipt.pending (RegistrationNativeWire.responsePacket receipt.response) digest coherent
  obtain ⟨capability, agreeEq, root, binding, application, serverBinding, keyId⟩ := agreement_root
    sharedTag hmac created reached receipt generated prekey pair row publicKey _ acceptedCoherent identity ephemeral kem expected
    authenticatedAt agreedAt agreeReply (sameRows.trans rows) agreeCalled
  rw [agreeEq] at remaining
  rw [lower_map] at remaining
  simp only [StateT.run_map, support_map] at remaining
  obtain ⟨⟨recordReply, recordedAt⟩, recordCalled, same⟩ := remaining
  have recordState : recordedAt = after := congrArg Prod.snd same
  have agreementGrowth := RegistrationNativePlatformAdAgreement.lower_cache (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created _ authenticatedAt agreedAt _ agreeCalled
  obtain ⟨_digest, _binding, _complete, _initialBinding, _consistent, prepared⟩ := RegistrationAd.server_admission_binding
    receipt.current receipt.pin receipt.availability receipt.token.agreement receipt.application receipt.initial receipt.started
  have serverFields := RegistrationAd.server_prepare_fields receipt.current receipt.token.agreement.pending
    receipt.pin.binding receipt.availability receipt.initial.candidate prepared
  have sender : capability.candidate.server_binding.identity_key_id = receipt.initial.candidate.server_identity_key_id := by
    exact (congrArg pqxdh.ServerBinding.identity_key_id serverBinding).trans (chosen.pinId.symm.trans serverFields.2.2.1.symm)
  have candidate := (RegistrationNativeServerContents.path_contents receipt.initial receipt.hashed receipt.trace.path).2.1
  have assigned : capability.candidate.assigned_key_id = receipt.initial.candidate.key_id :=
    keyId.trans (receipt.fields.2.2.2.1.trans (congrArg pqxdh.ServerRegistrationCandidate.key_id candidate))
  obtain ⟨completed, recordEq, kernel, completedAssigned⟩ := record_opens sharedTag hmac created reached receipt capability root
    ((congrArg session.CompletedRegistrationBinding.associated_data binding).trans sameAd.2.symm)
    (application.trans receipt.fields.2.2.2.2) sender assigned agreedAt recordedAt recordReply
    (extension.trans (authGrowth.trans agreementGrowth)) recordCalled
  refine ⟨completed, ?_, completedAssigned.trans (assigned.trans chosen.assigned), kernel⟩
  have returned : endingInner = .ok (some completed) := by
    have inner := (congrArg Prod.fst same).symm
    rw [recordEq] at inner
    exact inner
  exact endingReply.trans (congrArg RegistrationNativeFinishFactor.Ending.ofResult returned)

private theorem tree_success (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (reached : ((Option Response × Ledger) × Native) × Unit)
    (prefixSupported : some (created, reached) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds))
    (chosen : PinReceipt sharedTag hmac created reached)
    (result : (RustM RegistrationNativeFinishFactor.Ending × Env) × Native)
    (supported : result ∈ support (RegistrationNativeFinishLifetime.tree (taggedSetup sharedTag hmac) checks
      (taggedRepresentation sharedTag hmac) created wire chosen.receipt.pending
      (some (RegistrationNativeWire.responsePacket chosen.receipt.response)) chosen.receipt.owner chosen.receipt.oneTime reached.1.2)) :
    ∃ completed, result.1.1 = .ok (.finished (some completed)) ∧ completed.binding.assigned_key_id = 1#u64 ∧
      completed.kernel = PqxdhRecordLiftWorld.kernel .beacon
        (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
          (RegistrationBoundSource.rootValue chosen.receipt.token.agreement.root.bytes)).1,
          (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
            (RegistrationBoundSource.rootValue chosen.receipt.token.agreement.root.bytes)).2) := by
  let initial : RegistrationNativeMldsaShared.Local n Unit control :=
    (reached.1.2.beacons, (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world, reached.1.2))
  have lowered : (result.1.1, (reached.1.2.beacons, (result.1.2, result.2))) ∈ support
      ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (direct sharedTag hmac chosen.receipt.pending (RegistrationNativeWire.responsePacket chosen.receipt.response)
          chosen.receipt.owner chosen.receipt.oneTime)).run initial) := by
    rw [← body_direct]
    change (result.1.1, (reached.1.2.beacons, (result.1.2, result.2))) ∈ support
      ((fun inner : ((RustM RegistrationNativeFinishFactor.Ending × Owners) × Env) × Native =>
        (inner.1.1.1, (inner.1.1.2, (inner.1.2, inner.2)))) <$>
        (simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks
          (taggedRepresentation sharedTag hmac) created control)
          (((RegistrationNativeBeaconPhaseCommutation.lift (source := control)
            (RegistrationNativeFinishFactor.body (taggedSetup sharedTag hmac) wire chosen.receipt.pending
              (.Some (RegistrationNativeWire.responsePacket chosen.receipt.response)) chosen.receipt.owner chosen.receipt.oneTime)).run
              reached.1.2.beacons).run (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world))).run reached.1.2)
    rw [RegistrationNativeBeaconPhaseCommutation.lift_run]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, support_map]
    exact ⟨result, supported, rfl⟩
  exact direct_success sharedTag hmac bounds created reached prefixSupported chosen initial _ rfl (fun _ _ found => found)
    result.1.1 lowered

private theorem kernel_pair (seed : PqxdhRecordLiftSeed.Seed) :
    (PqxdhRecordLiftWorld.kernel .beacon seed).refined.send_chain = (PqxdhRecordLiftWorld.kernel .server seed).refined.receive_chain ∧
    (PqxdhRecordLiftWorld.kernel .beacon seed).refined.receive_chain = (PqxdhRecordLiftWorld.kernel .server seed).refined.send_chain ∧
    (PqxdhRecordLiftWorld.kernel .beacon seed).refined.control.send_sequence = 0#u64 ∧
    (PqxdhRecordLiftWorld.kernel .beacon seed).refined.control.receive_sequence = 1#u64 ∧
    (PqxdhRecordLiftWorld.kernel .server seed).refined.control.send_sequence = 1#u64 ∧
    (PqxdhRecordLiftWorld.kernel .server seed).refined.control.receive_sequence = 0#u64 := by
  have server := PqxdhRecordLiftWorld.kernel_exact .server seed
  have beacon := PqxdhRecordLiftWorld.kernel_exact .beacon seed
  change PqxdhRecordLiftSeed.serverKernel seed = .ok _ at server
  change PqxdhRecordLiftSeed.beaconKernel seed = .ok _ at beacon
  simp only [PqxdhRecordLiftSeed.serverKernel, PqxdhRecordLiftSeed.beaconKernel,
    ratchet.concrete.ConcreteRatchetKernel.from_counters, ratchet.refined.RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty,
    ratchet.refined.empty_material_slots, bind_tc_ok, RustM.ok.injEq] at server beacon
  rw [← server, ← beacon]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every supported actual typed Finish on the literal reached honest prefix succeeds with complementary consumed kernels. -/
theorem finish_callback (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    FinishCallbackClaim (n := n) sharedTag hmac bounds := by
  intro created reached prefixSupported response responseReply after supported
  obtain ⟨chosen⟩ := build_pin_receipt sharedTag hmac bounds created reached prefixSupported
  let receipt := chosen.receipt
  have responseEq : response = ⟨receipt.encoded, 1#u64⟩ := Option.some.inj (responseReply.symm.trans receipt.reply)
  subst response
  rw [receipt.decoded] at supported
  change after ∈ support (((RegistrationNativePlatformExperiment.liftNative
      (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit))
      (RegistrationNativeExperiment.beacon (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (RegistrationNativePlatformBeaconFinish.finish (taggedSetup sharedTag hmac) control wire 0
          (some (RegistrationNativeWire.responsePacket receipt.response))))).run reached.1.2).run reached.2) at supported
  have nativeSupported := RegistrationNativePlatformHashReceipt.native_support
    (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)) _ after.1 reached.2 after.2 supported
  rw [RegistrationNativeFinishLifetime.complete (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
    wire 0 receipt.owner receipt.pending receipt.oneTime (some (RegistrationNativeWire.responsePacket receipt.response))
    reached.1.2 receipt.found receipt.phase receipt.ready, support_map] at nativeSupported
  obtain ⟨bodyResult, bodyCalled, postEq⟩ := nativeSupported
  obtain ⟨completed, returned, assigned, beaconKernel⟩ := tree_success sharedTag hmac bounds created reached prefixSupported chosen bodyResult bodyCalled
  simp only [returned, RegistrationNativeFinishTerminalTree.bytes, RegistrationNativeFinishTerminalTree.after] at postEq
  let assembled := RegistrationNativeFinishTerminalTree.assemble reached.1.2.beacons bodyResult.1.2 bodyResult.2
  let final := RegistrationNativeFinishTerminal.installed 0 receipt.owner completed assembled
  have afterNative : after.1.2 = final := (congrArg Prod.snd postEq).symm
  have afterReply : after.1.1 = .ok (some (TranscriptAuthParts.absSlice completed.application)) := (congrArg Prod.fst postEq).symm
  have bodyOwners := RegistrationNativeFinishBodySafety.raw_owners (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created wire receipt.pending (.Some (RegistrationNativeWire.responsePacket receipt.response))
    receipt.owner receipt.oneTime (RegistrationWorldAgreementCompiler.erase reached.1.2.server.world) reached.1.2 bodyResult bodyCalled
  have ready : PqxdhRecordLiftWorld.BeaconReady assembled.server.world.world.1 receipt.owner.worldOwner := by
    change bodyResult.2.server.world.world.1.owners[receipt.owner.worldOwner]? = some (.inactive .initSent)
    rw [bodyOwners]
    exact receipt.ready
  have ownerFound : final.beacons[0]? = some {receipt.owner with phase := .established ⟨completed.control, completed.binding, completed.application⟩} :=
    RegistrationNativeFinishTerminal.installed_owner 0 receipt.owner completed assembled receipt.found
  have worldFound := RegistrationNativeFinishTerminal.installed_world 0 receipt.owner completed assembled ready
  have frame := RegistrationNativePlatformSdkServerFrame.finish_after 0 receipt.owner
    (RegistrationResponse.abortedState receipt.pending) (.ok (.finished (some completed))) reached.1.2.beacons bodyResult.1.2 bodyResult.2
  have bodyFrame := RegistrationNativePlatformSdkServerFrame.finish_tree (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created wire receipt.pending (some (RegistrationNativeWire.responsePacket receipt.response))
    receipt.owner receipt.oneTime reached.1.2 bodyResult bodyCalled
  have framed := frame.trans bodyFrame
  have serverSame : final.server.world.world.1.server = reached.1.2.server.world.world.1.server :=
    congrArg RegistrationNativePlatformSdkServerFrame.ServerImage.records framed
  have serverFound : final.server.world.world.1.server = some receipt.server := serverSame.trans receipt.installed
  have serverKernel : receipt.peer.kernel = PqxdhRecordLiftWorld.kernel .server
      (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1,
        (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
          (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).2) :=
    receipt.kernel.trans (server_kernel sharedTag hmac created reached receipt)
  have paired := kernel_pair
    (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
      (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1,
      (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).2)
  refine ⟨TranscriptAuthParts.absSlice completed.application,
    {receipt.owner with phase := .established ⟨completed.control, completed.binding, completed.application⟩},
    ⟨completed.control, completed.binding, completed.application⟩, receipt.server, receipt.peer,
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩, completed.kernel,
    afterReply, ?_, rfl, assigned, ?_, receipt.peerFound, ?_, assigned, ?_⟩
  · rw [afterNative]
    exact ownerFound
  · rw [afterNative]
    exact serverFound
  · rw [afterNative]
    exact worldFound
  · rw [beaconKernel, serverKernel]
    exact paired

#guard_full_output_values finish_callback includes [build_pin_receipt, tree_success, kernel_pair, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.record_opens, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.server_kernel, RegistrationNativeFinishLifetime.complete, RegistrationNativeFinishTerminal.installed_world, RegistrationNativePlatformSdkServerFrame.finish_tree]
#guard_full_output_values finish_callback excludes [RegistrationNativeAdInitFields.same_request_fields, RegistrationAdHashAgreement.init_fields_from_cache, RegistrationAdHashIdentity.completed_identities_of_ad_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.Success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.Success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.FinishCallbackClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.FinishCallbackClaim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.finish_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.finish_callback

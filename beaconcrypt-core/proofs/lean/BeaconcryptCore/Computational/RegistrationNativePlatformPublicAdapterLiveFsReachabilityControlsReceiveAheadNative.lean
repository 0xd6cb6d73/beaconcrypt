-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep
/-! The receive-ahead continuation on the actual configured tagged typed runtime of the control. The typed Beacon and Server send and raw-receive callbacks run exactly their World steps (raw receives have no transport refusal) and reinstall the reached World into the native state, keeping the Beacon frontend owners and the KEM pool. So one more send by the selected sender, followed by the opposite role's actual typed raw receive of exactly the returned ciphertext, is accepted and installs the skipped keys on the receiver's stored kernel, under the directional session description of the World-level statement. These hold for every shared KEM tag and HMAC of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (step)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld (Skipped)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "implementation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
private abbrev control := RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev AD := Std.Array U8 151#usize
private abbrev Peer := RawCtxServerRouting.Peer AD
variable {n : Nat}

private theorem world_run {A : Type} (work : RegistrationNativePlatformOrdinaryWorld.M n Unit A)
    (before : Native n) (previous : Unit) :
    ((RegistrationNativePlatformOrdinaryExperiment.world work).run before).run previous =
      (fun after => ((after.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before after.1.2), after.2)) <$>
        (work.run before.server.world.world.1).run previous := by
  change ((fun value => (value.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before value.2)) <$>
    work.run before.server.world.world.1).run previous = _
  rw [StateT.run_map]

/-- Reinstalling a World keeps the Beacon frontend owners and the KEM pool and exposes exactly that World. -/
theorem replace_fields (before : Native n) (after : PqxdhRecordLiftWorld.State n) :
    (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before after).server.world.world.1 = after ∧
      (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before after).beacons = before.beacons ∧
      (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before after).pool = before.pool :=
  ⟨rfl, rfl, rfl⟩

/-- The typed Server raw callback runs exactly the World Server raw step and reinstalls its World. -/
theorem server_raw_lower (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bytes : Pqxdh.Bytes) (before : Native n) (previous : Unit)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × Native n) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.serverRaw bytes))).run before).run previous)) :
    ∃ actual, actual ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr bytes)).run before.server.world.world.1).run previous) ∧
      result = ((actual.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before actual.1.2), actual.2) := by
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.world
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inl (.inr bytes)))))).run before).run previous) at supported
  rw [world_run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  exact ⟨actual, called, same.symm⟩

/-- The typed Beacon raw callback of a present frontend owner runs exactly the World raw step of its World owner. -/
theorem beacon_raw_lower (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (index : Nat) (bytes : Pqxdh.Bytes) (before : Native n)
    (selectedOwner : RegistrationNativeBeaconFrontend.Owner control) (foundOwner : before.beacons[index]? = some selectedOwner)
    (previous : Unit) (result : (core.option.Option RawCtxWholeOwner.Decrypted × Native n) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.beaconRaw index bytes))).run before).run previous)) :
    ∃ actual, actual ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame
      selectedOwner.worldOwner (.inr bytes)).run before.server.world.world.1).run previous) ∧
      result = ((actual.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before actual.1.2), actual.2) := by
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.record (taggedSetup sharedTag hmac)
    RegistrationNativeConcreteCodec.wire reserveFrame route (.inr (index, .inr bytes)) control).run before).run previous) at supported
  simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run] at supported
  rw [foundOwner] at supported
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.world
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inr (selectedOwner.worldOwner, .inr bytes)))))).run before).run previous) at supported
  rw [world_run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  exact ⟨actual, called, same.symm⟩

private theorem next_fits (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20) (sequence sender : Nat) :
    CborRecordWorldClient.nextFits plaintext.length sequence sender = true := by
  apply decide_eq_true
  have seqLen := (CborSizing.argumentLen_bounds (sequence + 1)).2
  have senderLen := (CborSizing.argumentLen_bounds sender).2
  have bodyLen := (CborSizing.argumentLen_bounds (plaintext.length + 80)).2
  simp only [CborSizing.frameLen, CborSizing.byteStringLen, CborSizing.maxMessageSize]
  omega

/-- The typed Server send callback of a stored peer runs exactly the World Server send step and reinstalls its World. -/
theorem server_send_lower (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (kid : U64) (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20)
    (before : Native n) (server : PqxdhRecordLiftWorld.Server) (selected : before.server.world.world.1.server = some server)
    (peer : Peer) (found : server.records.server.peers kid = some peer) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.serverSend kid plaintext))).run before).run previous)) :
    ∃ actual, actual ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inl (plaintext, kid))).run before.server.world.world.1).run previous) ∧
      result = ((actual.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before actual.1.2), actual.2) := by
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.world
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inl (.inl (plaintext, kid))))))).run before).run previous) at supported
  rw [world_run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have unrefused : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inl (.inl (plaintext, kid)))))
      (CborRecordWorldCursor.worldShell before.server.world.world.1) = none := by
    simp only [CborRecordWorldClient.refusal, CborRecordWorldCursor.worldShell, selected, Option.map_some, found,
      next_fits plaintext small, ite_true]
  have guardedEq : (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inl (.inl (plaintext, kid)))))).run before.server.world.world.1 =
      (RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
        (.inl (plaintext, kid))).run before.server.world.world.1 := by
    simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, unrefused]
    rfl
  rw [guardedEq] at called
  exact ⟨actual, called, same.symm⟩

/-- The typed Beacon send callback of a present established frontend owner runs exactly the World Beacon send step. -/
theorem beacon_send_lower (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (index : Nat) (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20)
    (before : Native n) (selectedOwner : RegistrationNativeBeaconFrontend.Owner control)
    (foundOwner : before.beacons[index]? = some selectedOwner) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel)
    (selected : before.server.world.world.1.owners[selectedOwner.worldOwner]? = some (.established shell kernel))
    (previous : Unit) (result : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.beaconSend index plaintext))).run before).run previous)) :
    ∃ actual, actual ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame
      selectedOwner.worldOwner (.inl plaintext)).run before.server.world.world.1).run previous) ∧
      result = ((actual.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before actual.1.2), actual.2) := by
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.record (taggedSetup sharedTag hmac)
    RegistrationNativeConcreteCodec.wire reserveFrame route (.inr (index, .inl plaintext)) control).run before).run previous) at supported
  simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run] at supported
  rw [foundOwner] at supported
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.world
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inr (selectedOwner.worldOwner, .inl plaintext)))))).run before).run previous) at supported
  rw [world_run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have unrefused : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inr (selectedOwner.worldOwner, .inl plaintext))))
      (CborRecordWorldCursor.worldShell before.server.world.world.1) = none := by
    simp only [CborRecordWorldClient.refusal, CborRecordWorldCursor.worldShell, selected, Option.bind_some,
      next_fits plaintext small, ite_true]
  have guardedEq : (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inr (selectedOwner.worldOwner, .inl plaintext))))).run before.server.world.world.1 =
      (RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame selectedOwner.worldOwner
        (.inl plaintext)).run before.server.world.world.1 := by
    simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, unrefused]
    rfl
  rw [guardedEq] at called
  exact ⟨actual, called, same.symm⟩

/-- Beacon to Server on the typed runtime: Beacon owner `index` sends once more and the Server's typed raw receive of exactly the returned ciphertext is accepted and installs the skipped keys on peer `kid`. -/
theorem beacon_to_server (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (before : Native n)
    (server : PqxdhRecordLiftWorld.Server) (selected : before.server.world.world.1.server = some server)
    (kid : U64) (peer : Peer) (found : server.records.server.peers kid = some peer)
    (index : Nat) (selectedOwner : RegistrationNativeBeaconFrontend.Owner control)
    (foundOwner : before.beacons[index]? = some selectedOwner) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel)
    (established : before.server.world.world.1.owners[selectedOwner.worldOwner]? = some (.established shell kernel))
    (identity : shell.identityKeyId = kid)
    (associated : PqxdhRefinement.absBytes shell.associatedData = PqxdhRefinement.absBytes peer.metadata)
    (valid : refined.ValidRefined peer.kernel.refined) (empty : peer.kernel.refined.control.receive_cache.len.val = 0)
    (ahead : Nat) (chain : kernel.refined.send_chain = (step (execute hmac))^[ahead] peer.kernel.refined.receive_chain)
    (counter : kernel.refined.control.send_sequence.val = peer.kernel.refined.control.receive_sequence.val + ahead)
    (gap : ahead ≤ 50) (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (previous : Unit) (sent : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (sending : sent ∈ support (((implementation sharedTag hmac created owned (.inr (.beaconSend index plaintext))).run before).run previous)) :
    ∃ message, sent.1.1 = some message ∧ message.sequence.val = peer.kernel.refined.control.receive_sequence.val + ahead + 1 ∧
      ∀ received ∈ support (((implementation sharedTag hmac created owned (.inr (.serverRaw message.ciphertext))).run sent.1.2).run sent.2),
      (∃ decrypted, received.1.1 = .Some decrypted ∧ decrypted.plaintext = plaintext) ∧
      ∃ currentServer currentPeer, received.1.2.server.world.world.1.server = some currentServer ∧
        currentServer.records.server.peers kid = some currentPeer ∧ currentPeer.identity = peer.identity ∧
        currentPeer.metadata = peer.metadata ∧ Skipped hmac peer.kernel currentPeer.kernel message.sequence ∧
        received.1.2.server.world.world.1.owners = sent.1.2.server.world.world.1.owners ∧
        received.1.2.beacons = before.beacons := by
  obtain ⟨actual, called, sentEq⟩ := beacon_send_lower sharedTag hmac created owned index plaintext small before selectedOwner
    foundOwner shell kernel established previous sent sending
  obtain ⟨message, returned, sequenceEq, accepts⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.beacon_to_server sharedTag hmac plaintext
      nonempty small before.server.world.world.1 server selected kid peer found selectedOwner.worldOwner shell kernel established
      identity associated valid empty ahead chain counter gap available previous actual called
  subst sentEq
  refine ⟨message, returned, sequenceEq, ?_⟩
  intro received receiving
  obtain ⟨raw, rawCalled, receivedEq⟩ := server_raw_lower sharedTag hmac created owned message.ciphertext
    (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before actual.1.2) actual.2 received receiving
  obtain ⟨⟨decrypted, accepted, plain⟩, currentServer, currentPeer, stored, peerAt, sameIdentity, sameMetadata, skipped, owners⟩ :=
    accepts raw rawCalled
  subst receivedEq
  exact ⟨⟨decrypted, accepted, plain⟩, currentServer, currentPeer, stored, peerAt, sameIdentity, sameMetadata, skipped, owners, rfl⟩

/-- Server to Beacon on the typed runtime: Server peer `kid` sends once more and Beacon owner `index`'s typed raw receive of exactly the returned ciphertext is accepted and installs the skipped keys on its World owner. -/
theorem server_to_beacon (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (before : Native n)
    (server : PqxdhRecordLiftWorld.Server) (selected : before.server.world.world.1.server = some server)
    (kid : U64) (peer : Peer) (found : server.records.server.peers kid = some peer)
    (index : Nat) (selectedOwner : RegistrationNativeBeaconFrontend.Owner control)
    (foundOwner : before.beacons[index]? = some selectedOwner) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel)
    (established : before.server.world.world.1.owners[selectedOwner.worldOwner]? = some (.established shell kernel))
    (pinned : server.sender = shell.control.server_binding.identity_key_id)
    (associated : PqxdhRefinement.absBytes peer.metadata = PqxdhRefinement.absBytes shell.associatedData)
    (valid : refined.ValidRefined kernel.refined) (empty : kernel.refined.control.receive_cache.len.val = 0)
    (ahead : Nat) (chain : peer.kernel.refined.send_chain = (step (execute hmac))^[ahead] kernel.refined.receive_chain)
    (counter : peer.kernel.refined.control.send_sequence.val = kernel.refined.control.receive_sequence.val + ahead)
    (gap : ahead ≤ 50) (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (previous : Unit) (sent : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (sending : sent ∈ support (((implementation sharedTag hmac created owned (.inr (.serverSend kid plaintext))).run before).run previous)) :
    ∃ message, sent.1.1 = some message ∧ message.sequence.val = kernel.refined.control.receive_sequence.val + ahead + 1 ∧
      ∀ received ∈ support (((implementation sharedTag hmac created owned (.inr (.beaconRaw index message.ciphertext))).run sent.1.2).run sent.2),
      (∃ decrypted, received.1.1 = .Some decrypted ∧ decrypted.plaintext = plaintext) ∧
      ∃ current, received.1.2.server.world.world.1.owners[selectedOwner.worldOwner]? = some (.established shell current) ∧
        Skipped hmac kernel current message.sequence ∧
        received.1.2.server.world.world.1.server = sent.1.2.server.world.world.1.server ∧
        received.1.2.beacons = before.beacons := by
  obtain ⟨actual, called, sentEq⟩ := server_send_lower sharedTag hmac created owned kid plaintext small before server selected
    peer found previous sent sending
  obtain ⟨message, returned, sequenceEq, accepts⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.server_to_beacon sharedTag hmac plaintext
      nonempty small before.server.world.world.1 server selected kid peer found selectedOwner.worldOwner shell kernel established
      pinned associated valid empty ahead chain counter gap available previous actual called
  subst sentEq
  refine ⟨message, returned, sequenceEq, ?_⟩
  intro received receiving
  obtain ⟨raw, rawCalled, receivedEq⟩ := beacon_raw_lower sharedTag hmac created owned index message.ciphertext
    (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before actual.1.2) selectedOwner foundOwner actual.2 received receiving
  obtain ⟨⟨decrypted, accepted, plain⟩, current, stored, skipped, serverKept⟩ := accepts raw rawCalled
  subst receivedEq
  exact ⟨⟨decrypted, accepted, plain⟩, current, stored, skipped, serverKept, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.replace_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.replace_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_raw_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_raw_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_raw_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_raw_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_send_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_send_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_send_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_send_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_to_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_to_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_to_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_to_beacon

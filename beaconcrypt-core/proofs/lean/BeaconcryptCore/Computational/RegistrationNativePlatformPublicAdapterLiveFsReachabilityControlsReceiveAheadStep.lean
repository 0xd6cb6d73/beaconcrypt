-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformOriginConcreteCodec
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRouting
/-! One more send followed by the opposite role's actual raw receive of exactly the returned ciphertext, on the World of the actual tagged control with its concrete wire codec and its concrete sender router. The paired session is described by its directional state: the receiver has an empty skipped-key cache at receive counter `r` and receive chain `c`, and the sender's send chain is `m` functional KDF steps along `c` at send counter `r + m`, with `m ≤ 50`. The two roles agree on the session associated data; the Beacon's own key ID routes to the Server peer (Beacon to Server), or the Server's sender ID is the Server key ID pinned by the Beacon (Server to Beacon). Then the send returns a ciphertext, every reached receive of it returns the plaintext, and the receiver's new kernel holds every skipped sequence strictly between `r` and the new sequence `r + m + 1`, each with its message key relative to `c`. In particular sequence `r + m`, the sender's previous message, holds exactly the material that sender used for it. These hold for every shared KEM tag and HMAC of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (step keyAt tested_material)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept (receiverPreimage)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld (Skipped)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept (server_raw_accepts beacon_raw_accepts)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld (Receipt server_send_cached beacon_send_cached)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
private abbrev AD := Std.Array U8 151#usize
private abbrev Peer := RawCtxServerRouting.Peer AD
variable {n : Nat}

/-- The frame a receipt's ciphertext renders. -/
private theorem receipt_frame (hmac : HmacSha512) (kernel : ConcreteRatchetKernel) (context : RawCtxSourceSend.SealContext)
    (message : RawCtxSourceSend.Encrypted) (cache : CtxRomAuth.CtxRO.QueryCache) (receipt : Receipt hmac kernel context message cache)
    (small : context.plaintext.length ≤ 20) :
    ∃ frame digest, message.ciphertext = CborTransport.render frame ∧ (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire).frameRead message.ciphertext = some frame ∧
      route message.ciphertext = some frame.sender ∧ message.ciphertext.isEmpty = false ∧
      frame.sender = context.senderId ∧ frame.sequence.val = kernel.refined.control.send_sequence.val + 1 ∧
      frame.payload = context.plaintext ++ List.replicate 16 0 ++ digest.toList ∧ message.sequence = frame.sequence ∧
      cache ((), Pqxdh.ctxPreimage (RepresentationBridge.absMaterial (interpretedStep (execute hmac) kernel.refined.send_chain).material)
        ⟨context.associatedData, frame.sequence.val, frame.sender.val⟩ (List.replicate 16 0)) = some digest := by
  obtain ⟨args, digest, ⟨material, sequence, contextEq⟩, messageEq, cached⟩ := receipt
  let frame := RawCtxSourceSeal.frame args context.plaintext (List.replicate 16 0) digest.toList
  have bytesEq : message.ciphertext = CborTransport.render frame := by rw [messageEq]; rfl
  have fits : CborSizing.frameLen frame.sequence.val frame.sender.val frame.payload.length ≤ CborSizing.maxMessageSize := by
    have seqLen := (CborSizing.argumentLen_bounds frame.sequence.val).2
    have senderLen := (CborSizing.argumentLen_bounds frame.sender.val).2
    have bodyLen := (CborSizing.argumentLen_bounds frame.payload.length).2
    have payloadLen : frame.payload.length = context.plaintext.length + 80 := by
      simp only [frame, RawCtxSourceSeal.frame, List.length_append, List.length_replicate, List.Vector.toList_length]
    simp only [CborSizing.frameLen, CborSizing.byteStringLen, CborSizing.maxMessageSize]
    omega
  have decoded : (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire).frameRead message.ciphertext = some frame := by
    rw [bytesEq]
    exact RegistrationNativePlatformOriginConcreteCodec.canonical frame fits
  have positive : 0 < (CborTransport.render frame).length := by
    rw [CborTransport.render_length frame (by
      simp only [frame, RawCtxSourceSeal.frame, List.length_append, List.length_replicate, List.Vector.toList_length]
      omega)]
    simp only [CborSizing.frameLen]
    omega
  have nonempty : message.ciphertext.isEmpty = false := by
    rw [bytesEq]
    cases rendered : CborTransport.render frame with
    | nil => rw [rendered] at positive; simp at positive
    | cons => rfl
  refine ⟨frame, digest, bytesEq, decoded, RegistrationNativePlatformPublicAdapterRouting.agreement _ _ decoded, nonempty, ?_, ?_, rfl,
    by rw [messageEq]; rfl, ?_⟩
  · change args.context.senderId = _
    rw [contextEq]
  · exact sequence
  · rw [← material]
    have same : RawCtxSourceSeal.hashInput args (List.replicate 16 0) = Pqxdh.ctxPreimage (RepresentationBridge.absMaterial args.material)
        ⟨context.associatedData, frame.sequence.val, frame.sender.val⟩ (List.replicate 16 0) := by
      simp only [RawCtxSourceSeal.hashInput, frame, RawCtxSourceSeal.frame, contextEq]
    rw [← same]
    exact cached

/-- Beacon to Server: one more Beacon send followed by the Server's actual raw receive of exactly the returned ciphertext. -/
theorem beacon_to_server (sharedTag : RootOutput) (hmac : HmacSha512) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (before : PqxdhRecordLiftWorld.State n) (server : PqxdhRecordLiftWorld.Server) (selected : before.server = some server)
    (kid : U64) (peer : Peer) (found : server.records.server.peers kid = some peer)
    (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel)
    (established : before.owners[owner]? = some (.established shell kernel))
    (identity : shell.identityKeyId = kid)
    (associated : PqxdhRefinement.absBytes shell.associatedData = PqxdhRefinement.absBytes peer.metadata)
    (valid : refined.ValidRefined peer.kernel.refined) (empty : peer.kernel.refined.control.receive_cache.len.val = 0)
    (ahead : Nat) (chain : kernel.refined.send_chain = (step (execute hmac))^[ahead] peer.kernel.refined.receive_chain)
    (counter : kernel.refined.control.send_sequence.val = peer.kernel.refined.control.receive_sequence.val + ahead)
    (gap : ahead ≤ 50) (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (previous : Unit) (sent : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (sending : sent ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame owner
      (.inl plaintext)).run before).run previous)) :
    ∃ message, sent.1.1 = some message ∧ message.sequence.val = peer.kernel.refined.control.receive_sequence.val + ahead + 1 ∧
      ∀ received ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
        (.inr message.ciphertext)).run sent.1.2).run sent.2),
      (∃ decrypted, received.1.1 = .Some decrypted ∧ decrypted.plaintext = plaintext) ∧
      ∃ currentServer currentPeer, received.1.2.server = some currentServer ∧
        currentServer.records.server.peers kid = some currentPeer ∧ currentPeer.identity = peer.identity ∧
        currentPeer.metadata = peer.metadata ∧ Skipped hmac peer.kernel currentPeer.kernel message.sequence ∧
        received.1.2.owners = sent.1.2.owners := by
  obtain ⟨message, returned, receipt, serverKept⟩ := beacon_send_cached sharedTag hmac codec plaintext nonempty small owner before
    shell kernel established available previous sent sending
  obtain ⟨frame, digest, _bytes, decoded, routed, nonemptyBytes, senderEq, sequenceEq, payload, messageSequence, cached⟩ :=
    receipt_frame hmac kernel _ message _ receipt small
  refine ⟨message, returned, by rw [messageSequence, sequenceEq, counter], ?_⟩
  intro received receiving
  have senderKid : frame.sender = kid := senderEq.trans identity
  have serverAfter : sent.1.2.server = some server := serverKept.trans selected
  have future : peer.kernel.refined.control.receive_sequence.val < frame.sequence.val := by omega
  have offset : frame.sequence.val - peer.kernel.refined.control.receive_sequence.val - 1 = ahead := by omega
  obtain ⟨accepted, rest⟩ := server_raw_accepts sharedTag hmac codec route message.ciphertext nonemptyBytes kid
    (by rw [routed, senderKid]) sent.1.2 server serverAfter peer found frame decoded senderKid valid empty future (by omega)
    plaintext digest (by simpa using nonempty) payload (by
      unfold receiverPreimage
      rw [offset, ← associated]
      have material : keyAt (execute hmac) peer.kernel.refined.receive_chain ahead =
          (interpretedStep (execute hmac) kernel.refined.send_chain).material := by
        rw [chain]
        rfl
      rw [material]
      exact cached) sent.2 received receiving
  rw [messageSequence]
  exact ⟨⟨_, accepted, rfl⟩, rest⟩

/-- Server to Beacon: one more Server peer send followed by the Beacon's actual raw receive of exactly the returned ciphertext. -/
theorem server_to_beacon (sharedTag : RootOutput) (hmac : HmacSha512) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (before : PqxdhRecordLiftWorld.State n) (server : PqxdhRecordLiftWorld.Server) (selected : before.server = some server)
    (kid : U64) (peer : Peer) (found : server.records.server.peers kid = some peer)
    (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel)
    (established : before.owners[owner]? = some (.established shell kernel))
    (pinned : server.sender = shell.control.server_binding.identity_key_id)
    (associated : PqxdhRefinement.absBytes peer.metadata = PqxdhRefinement.absBytes shell.associatedData)
    (valid : refined.ValidRefined kernel.refined) (empty : kernel.refined.control.receive_cache.len.val = 0)
    (ahead : Nat) (chain : peer.kernel.refined.send_chain = (step (execute hmac))^[ahead] kernel.refined.receive_chain)
    (counter : peer.kernel.refined.control.send_sequence.val = kernel.refined.control.receive_sequence.val + ahead)
    (gap : ahead ≤ 50) (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (previous : Unit) (sent : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (sending : sent ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inl (plaintext, kid))).run before).run previous)) :
    ∃ message, sent.1.1 = some message ∧ message.sequence.val = kernel.refined.control.receive_sequence.val + ahead + 1 ∧
      ∀ received ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame owner
        (.inr message.ciphertext)).run sent.1.2).run sent.2),
      (∃ decrypted, received.1.1 = .Some decrypted ∧ decrypted.plaintext = plaintext) ∧
      ∃ current, received.1.2.owners[owner]? = some (.established shell current) ∧
        Skipped hmac kernel current message.sequence ∧ received.1.2.server = sent.1.2.server := by
  obtain ⟨message, returned, receipt, ownersKept⟩ := server_send_cached sharedTag hmac codec route plaintext nonempty small kid before
    server selected peer found available previous sent sending
  obtain ⟨frame, digest, _bytes, decoded, _routed, nonemptyBytes, senderEq, sequenceEq, payload, messageSequence, cached⟩ :=
    receipt_frame hmac peer.kernel _ message _ receipt small
  refine ⟨message, returned, by rw [messageSequence, sequenceEq, counter], ?_⟩
  intro received receiving
  have senderPin : frame.sender = shell.control.server_binding.identity_key_id := senderEq.trans pinned
  have ownerAfter : sent.1.2.owners[owner]? = some (.established shell kernel) := by rw [ownersKept]; exact established
  have future : kernel.refined.control.receive_sequence.val < frame.sequence.val := by omega
  have offset : frame.sequence.val - kernel.refined.control.receive_sequence.val - 1 = ahead := by omega
  obtain ⟨accepted, rest⟩ := beacon_raw_accepts sharedTag hmac codec message.ciphertext nonemptyBytes owner sent.1.2 shell kernel
    ownerAfter frame decoded senderPin valid empty future (by omega) plaintext digest (by simpa using nonempty) payload (by
      unfold receiverPreimage
      rw [offset, ← associated]
      have material : keyAt (execute hmac) kernel.refined.receive_chain ahead =
          (interpretedStep (execute hmac) peer.kernel.refined.send_chain).material := by
        rw [chain]
        rfl
      rw [material]
      exact cached) sent.2 received receiving
  rw [messageSequence]
  exact ⟨⟨_, accepted, rfl⟩, rest⟩

/-- The skipped slot of the sender's previous message holds exactly the material the sender used for it. -/
theorem previous_slot (hmac : HmacSha512) (entry after : ConcreteRatchetKernel) (ahead : Nat) (target : U64)
    (positive : 0 < ahead) (position : target.val = entry.refined.control.receive_sequence.val + ahead + 1)
    (skipped : Skipped hmac entry after target) (tested : U64)
    (testedPosition : tested.val = entry.refined.control.receive_sequence.val + ahead) :
    RawCtxProtocolReveals.skippedKey after tested =
      .Some (interpretedStep (execute hmac) ((step (execute hmac))^[ahead - 1] entry.refined.receive_chain)).material := by
  rw [skipped tested (by omega) (by omega),
    tested_material (execute hmac) entry.refined.receive_chain entry.refined.control.receive_sequence.val (ahead - 1) tested
      (by omega)]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.beacon_to_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.beacon_to_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.server_to_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.server_to_beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.previous_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.previous_slot

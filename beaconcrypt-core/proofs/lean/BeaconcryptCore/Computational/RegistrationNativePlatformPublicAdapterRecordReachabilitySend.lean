-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete

/-! Finite ordinary sends of the actual tagged control preserve their selected stored peers, exact evolved chains, source publication coordinates and opposite-role state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux (Progress server_route_progress beacon_route_progress)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
attribute [local irreducible] interpretedStep RawCtxSourceHkdf.response
local notation "setup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
private abbrev AD := Std.Array U8 151#usize
private abbrev Peer := RawCtxServerRouting.Peer AD
variable {n : Nat} {Reader Response : Type}

private theorem tagged_server (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (plaintext : Pqxdh.Bytes) (kid : U64) :
    RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame route (.inl (plaintext, kid)) =
      RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (setup hmac) codec reserveFrame route (.inl (plaintext, kid)) := rfl

private theorem tagged_beacon (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (owner : Nat) (plaintext : Pqxdh.Bytes) :
    RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame owner (.inl plaintext) =
      RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (setup hmac) codec reserveFrame owner (.inl plaintext) := rfl

private theorem next_fits (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20) (sequence sender : Nat) :
    CborRecordWorldClient.nextFits plaintext.length sequence sender = true := by
  apply decide_eq_true
  have seqLen := (CborSizing.argumentLen_bounds (sequence + 1)).2
  have senderLen := (CborSizing.argumentLen_bounds sender).2
  have bodyLen := (CborSizing.argumentLen_bounds (plaintext.length + 80)).2
  simp only [CborSizing.frameLen, CborSizing.byteStringLen, CborSizing.maxMessageSize]
  omega

/-- The actual tagged Server World step publishes the next source position, evolves the selected chain and preserves all Beacon owners. -/
theorem server_step (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (kid : U64)
    (before : PqxdhRecordLiftWorld.State n) (selectedServer : PqxdhRecordLiftWorld.Server)
    (selected : before.server = some selectedServer) (peer : Peer) (found : selectedServer.records.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inl (plaintext, kid))).run before).run previous)) :
    ∃ message currentServer currentPeer, result.1.1 = some message ∧ result.1.2.server = some currentServer ∧
      currentServer.records.server.peers kid = some currentPeer ∧ message.keyId = kid ∧
      Progress hmac peer.kernel currentPeer.kernel message ∧ currentPeer.identity = peer.identity ∧
      currentPeer.metadata = peer.metadata ∧ result.1.2.owners = before.owners ∧
      result.1.2.seeds = before.seeds ∧ result.1.2.used = before.used := by
  rw [tagged_server] at supported
  simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
  change result ∈ support ((do
    let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
      (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
        (fun _ => selectedServer.sender) route codec.frameRead (.inl (plaintext, kid))).run selectedServer.records))).run before.primitive).run previous
    pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag (.inl (plaintext, kid))) performed.1.1.2
      {before with server := some {selectedServer with records := performed.1.1.1.2}, primitive := performed.1.2}), performed.2)) : ProbComp _) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨performed, called, same⟩ := supported
  cases same
  have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
          (fun _ => selectedServer.sender) route codec.frameRead (.inl (plaintext, kid))).run selectedServer.records))).run
            (before.primitive, previous)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨performed, called, rfl⟩
  obtain ⟨message, current, returned, stored, target, progress, identity, metadata, _raw⟩ :=
    server_route_progress hmac codec (fun _ => selectedServer.sender) route codec.frameRead plaintext nonempty small
      kid selectedServer.records peer found available (before.primitive, previous) (performed.1.1, (performed.1.2, performed.2)) actual
  exact ⟨message, {selectedServer with records := performed.1.1.1.2}, current, returned, rfl, stored,
    target, progress, identity, metadata, rfl, rfl, rfl⟩

/-- The actual tagged Beacon World step publishes the next source position, evolves its selected chain and preserves the whole Server. -/
theorem beacon_step (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (owner : Nat) (before : PqxdhRecordLiftWorld.State n) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel) (selected : before.owners[owner]? = some (.established shell kernel))
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame owner
      (.inl plaintext)).run before).run previous)) :
    ∃ message current, result.1.1 = some message ∧ result.1.2.owners[owner]? = some (.established shell current) ∧
      message.keyId = shell.control.server_binding.identity_key_id ∧ Progress hmac kernel current message ∧
      result.1.2.ownerRaw owner = before.ownerRaw owner ∧ result.1.2.server = before.server ∧
      result.1.2.seeds = before.seeds ∧ result.1.2.used = before.used := by
  rw [tagged_beacon] at supported
  simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
  change result ∈ support ((do
    let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inl plaintext)).run
        ⟨.established shell kernel, before.ownerRaw owner⟩))).run before.primitive).run previous
    pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) performed.1.1.2
      {before with owners := before.owners.set owner performed.1.1.1.2.phase
                   ownerRaw := Function.update before.ownerRaw owner performed.1.1.1.2.rawAttempts
                   primitive := performed.1.2}), performed.2)) : ProbComp _) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨performed, called, same⟩ := supported
  cases same
  have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inl plaintext)).run
          ⟨.established shell kernel, before.ownerRaw owner⟩))).run (before.primitive, previous)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨performed, called, rfl⟩
  obtain ⟨message, current, returned, phase, target, progress, raw⟩ := beacon_route_progress hmac codec codec.frameRead plaintext
    nonempty small shell kernel (before.ownerRaw owner) available (before.primitive, previous) (performed.1.1, (performed.1.2, performed.2)) actual
  refine ⟨message, current, returned, ?_, target, progress, ?_, rfl, rfl, rfl⟩
  · change (before.owners.set owner performed.1.1.1.2.phase)[owner]? = some (.established shell current)
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, phase]
  · change Function.update before.ownerRaw owner performed.1.1.1.2.rawAttempts owner = before.ownerRaw owner
    rw [Function.update_self, raw]

private theorem server_admitted (sharedTag : RootOutput) (hmac : HmacSha512)
    (wireCodec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20) (kid : U64)
    (before : PqxdhRecordLiftWorld.State n) (server : PqxdhRecordLiftWorld.Server)
    (selected : before.server = some server) (peer : Peer) (found : server.records.server.peers kid = some peer) :
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) wireCodec reserveFrame route
      (.inr (.inr (.inl (.inl (plaintext, kid)))))).run before =
      (RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) wireCodec reserveFrame route (.inl (plaintext, kid))).run before := by
  have admitted : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inl (.inl (plaintext, kid))))) (CborRecordWorldCursor.worldShell before) = none := by
    simp only [CborRecordWorldClient.refusal, CborRecordWorldCursor.worldShell, selected, Option.map_some, found,
      next_fits plaintext small, ite_true]
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, admitted]
  rfl

private theorem beacon_admitted (sharedTag : RootOutput) (hmac : HmacSha512)
    (wireCodec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20) (owner : Nat)
    (before : PqxdhRecordLiftWorld.State n) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel)
    (selected : before.owners[owner]? = some (.established shell kernel)) :
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) wireCodec reserveFrame route
      (.inr (.inr (.inr (owner, .inl plaintext))))).run before =
      (RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) wireCodec reserveFrame owner (.inl plaintext)).run before := by
  have admitted : CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inr (owner, .inl plaintext)))) (CborRecordWorldCursor.worldShell before) = none := by
    simp only [CborRecordWorldClient.refusal, CborRecordWorldCursor.worldShell, selected, Option.bind_some,
      next_fits plaintext small, ite_true]
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run, admitted]
  rfl

private abbrev control := RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
private abbrev Created := PqxdhLiveServerConstruction.Created AD
local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "implementation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation

private theorem world_run {A : Type} (work : RegistrationNativePlatformOrdinaryWorld.M n Unit A)
    (before : Native n) (previous : Unit) :
    ((RegistrationNativePlatformOrdinaryExperiment.world work).run before).run previous =
      (fun after => ((after.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before after.1.2), after.2)) <$>
        (work.run before.server.world.world.1).run previous := by
  change ((fun value => (value.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before value.2)) <$>
    work.run before.server.world.world.1).run previous = _
  rw [StateT.run_map]

/-- The actual tagged typed Server callback reaches the source step, preserving all native owners and the actual KEM pool. -/
theorem server_native_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (kid : U64)
    (before : Native n) (selectedServer : PqxdhRecordLiftWorld.Server)
    (selected : before.server.world.world.1.server = some selectedServer)
    (peer : Peer) (found : selectedServer.records.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.serverSend kid plaintext))).run before).run previous)) :
    ∃ message currentServer currentPeer, result.1.1 = some message ∧
      result.1.2.server.world.world.1.server = some currentServer ∧ currentServer.records.server.peers kid = some currentPeer ∧
      message.keyId = kid ∧ Progress hmac peer.kernel currentPeer.kernel message ∧
      currentPeer.identity = peer.identity ∧ currentPeer.metadata = peer.metadata ∧
      result.1.2.beacons = before.beacons ∧ result.1.2.pool = before.pool ∧
      result.1.2.server.world.world.1.owners = before.server.world.world.1.owners := by
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.world
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inl (.inl (plaintext, kid))))))).run before).run previous) at supported
  rw [world_run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  rw [server_admitted sharedTag hmac codec route plaintext small kid before.server.world.world.1 selectedServer selected peer found] at called
  obtain ⟨message, currentServer, currentPeer, returned, installed, stored, target, progress, identity, metadata, owners, _seeds, _used⟩ :=
    server_step sharedTag hmac codec route plaintext nonempty small kid before.server.world.world.1 selectedServer selected peer found
      available previous actual called
  cases same
  exact ⟨message, currentServer, currentPeer, returned, installed, stored, target, progress, identity, metadata, rfl, rfl, owners⟩

/-- The actual tagged typed Beacon callback reaches its stored World owner and preserves the native owners, KEM pool and whole Server. -/
theorem beacon_native_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (index : Nat) (before : Native n) (selectedOwner : RegistrationNativeBeaconFrontend.Owner control)
    (foundOwner : before.beacons[index]? = some selectedOwner) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel)
    (selected : before.server.world.world.1.owners[selectedOwner.worldOwner]? = some (.established shell kernel))
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.beaconSend index plaintext))).run before).run previous)) :
    ∃ message current, result.1.1 = some message ∧
      result.1.2.server.world.world.1.owners[selectedOwner.worldOwner]? = some (.established shell current) ∧
      message.keyId = shell.control.server_binding.identity_key_id ∧ Progress hmac kernel current message ∧
      result.1.2.beacons = before.beacons ∧ result.1.2.pool = before.pool ∧
      result.1.2.server.world.world.1.server = before.server.world.world.1.server := by
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.record (taggedSetup sharedTag hmac)
    RegistrationNativeConcreteCodec.wire reserveFrame route (.inr (index, .inl plaintext)) control).run before).run previous) at supported
  simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run] at supported
  rw [foundOwner] at supported
  change result ∈ support (((RegistrationNativePlatformOrdinaryExperiment.world
    (RegistrationNativePlatformOrdinaryWorld.guarded (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr (.inr (.inr (selectedOwner.worldOwner, .inl plaintext)))))).run before).run previous) at supported
  rw [world_run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  rw [beacon_admitted sharedTag hmac codec route plaintext small selectedOwner.worldOwner before.server.world.world.1 shell kernel selected] at called
  obtain ⟨message, current, returned, installed, target, progress, _raw, server, _seeds, _used⟩ :=
    beacon_step sharedTag hmac codec plaintext nonempty small selectedOwner.worldOwner before.server.world.world.1 shell kernel selected
      available previous actual called
  cases same
  exact ⟨message, current, returned, installed, target, progress, rfl, rfl, server⟩

/-- The public Server send lowers through the original complete ledger to exactly one actual typed Server callback. -/
theorem server_query (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (kid : U64) (plaintext : Slice U8) (ledger : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.handler crypto wire serverKid bounds .P
      (.inr (.serverSend kid plaintext))).run ledger =
      (fun reply => (reply, RegistrationNativeLedger.record ledger
        ⟨.inl (.inr (.serverSend kid (TranscriptAuthParts.absSlice plaintext))), reply⟩)) <$>
          (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend kid (TranscriptAuthParts.absSlice plaintext))) :
            OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
  rfl

/-- The public Beacon send retains its public owner operand and lowers through the original complete ledger to the actual typed callback. -/
theorem beacon_query (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (owner : Nat) (plaintext : Slice U8) (ledger : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.handler crypto wire serverKid bounds .P
      (.inr (.beaconSend owner plaintext))).run ledger =
      (fun reply => (reply, RegistrationNativeLedger.record ledger
        ⟨.inl (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext))), reply⟩)) <$>
          (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext))) :
            OracleComp RegistrationNativeRawAdapter.TypedSpec _) := by
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
  rfl

#guard_full_output_values server_native_step includes [server_step, server_admitted, RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.kdf_leaf, RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_write]
#guard_full_output_values beacon_native_step includes [beacon_step, beacon_admitted, RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.kdf_leaf, RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordWriter.frame_write]
#guard_full_output_values server_query includes [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
#guard_full_output_values beacon_query includes [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
#guard_full_output_values server_native_step excludes [RawCtxServerRouting.associatedBytes]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_native_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_native_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_query

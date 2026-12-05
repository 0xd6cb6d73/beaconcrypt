-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The directional session description that the receive-ahead continuation needs, and its transport along the honest fixture's sends. `Session hmac d m state` says that in the native state the Server peer `1` and the Beacon owner `0` of the registered session exist, the Beacon's key ID is `1`, the Server's sender ID is the Server key ID pinned by the Beacon, both roles agree on the session associated data, the receiver of direction `d` (Server peer for Beacon to Server, Beacon for Server to Beacon) holds a structurally valid kernel with an empty skipped-key cache at its post-Finish receive counter (`0` for the Server peer, `1` for the Beacon), and the sender's send chain is `m` functional KDF steps along the receiver's receive chain at send counter receive counter plus `m`. `Opened` collects the Finish-level facts that `FinishOpen.Success` does not export (receiver validity and empty caches, the Server sender pin and associated-data agreement). From `Success` and `Opened` the session holds with `m = 0`; every actual typed send by the selected sender advances `m` by one and leaves the receiver untouched; every actual typed primitive coin keeps it. These hold for every shared KEM tag and HMAC of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (step)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux (Progress)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen (Success)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "implementation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
private abbrev control := RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
variable {n : Nat}

/-- The receiver-side and chain/counter part of the session for each direction, on the Beacon kernel and the Server peer kernel. -/
def Directed (hmac : HmacSha512) : Direction → Nat → ConcreteRatchetKernel → ConcreteRatchetKernel → Prop
  | .beaconToServer, ahead, beacon, server =>
      refined.ValidRefined server.refined ∧ server.refined.control.receive_cache.len.val = 0 ∧
        server.refined.control.receive_sequence.val = 0 ∧
        beacon.refined.send_chain = (step (execute hmac))^[ahead] server.refined.receive_chain ∧
        beacon.refined.control.send_sequence.val = server.refined.control.receive_sequence.val + ahead
  | .serverToBeacon, ahead, beacon, server =>
      refined.ValidRefined beacon.refined ∧ beacon.refined.control.receive_cache.len.val = 0 ∧
        beacon.refined.control.receive_sequence.val = 1 ∧
        server.refined.send_chain = (step (execute hmac))^[ahead] beacon.refined.receive_chain ∧
        server.refined.control.send_sequence.val = beacon.refined.control.receive_sequence.val + ahead

/-- The registered session of the fixture with its directional description at offset `ahead`. -/
def Session (hmac : HmacSha512) (direction : Direction) (ahead : Nat) (state : Native n) : Prop :=
  ∃ server peer owner shell kernel,
    state.server.world.world.1.server = some server ∧ server.records.server.peers 1#u64 = some peer ∧
    state.beacons[0]? = some owner ∧
    state.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
    shell.identityKeyId = 1#u64 ∧ server.sender = shell.control.server_binding.identity_key_id ∧
    PqxdhRefinement.absBytes shell.associatedData = PqxdhRefinement.absBytes peer.metadata ∧
    Directed hmac direction ahead kernel peer.kernel

/-- The Finish-level facts not exported by `FinishOpen.Success`: both registered kernels are structurally valid with empty skipped-key caches, the Server sender ID is the Server key ID pinned by the Beacon, and both roles agree on the session associated data. -/
def Opened (state : Native n) : Prop :=
  ∃ server peer owner shell kernel,
    state.server.world.world.1.server = some server ∧ server.records.server.peers 1#u64 = some peer ∧
    state.beacons[0]? = some owner ∧
    state.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
    refined.ValidRefined peer.kernel.refined ∧ peer.kernel.refined.control.receive_cache.len.val = 0 ∧
    refined.ValidRefined kernel.refined ∧ kernel.refined.control.receive_cache.len.val = 0 ∧
    server.sender = shell.control.server_binding.identity_key_id ∧
    PqxdhRefinement.absBytes shell.associatedData = PqxdhRefinement.absBytes peer.metadata

private theorem established_inj {shell shell' : PqxdhRecordLiftInterface.BeaconShell} {kernel kernel' : ConcreteRatchetKernel}
    (same : PqxdhRecordLiftBeacon.Phase.established shell kernel = .established shell' kernel') :
    shell = shell' ∧ kernel = kernel' := by
  injection same with left right
  exact ⟨left, right⟩

/-- Directly after the actual completed Finish, `Success` and `Opened` give the session at offset zero in both directions. -/
theorem session_base (hmac : HmacSha512) (direction : Direction) (after : (RustM (Option Pqxdh.Bytes) × Native n) × Unit)
    (completed : Success after) (opened : Opened after.1.2) : Session hmac direction 0 after.1.2 := by
  obtain ⟨_application, owner, _established, server, peer, shell, kernel, _reply, ownerAt, _phase, _key,
    serverAt, peerAt, kernelAt, shellKey, pairedSend, pairedReceive, beaconSend, beaconReceive, serverSend, serverReceive⟩ := completed
  obtain ⟨server', peer', owner', shell', kernel', serverAt', peerAt', ownerAt', kernelAt',
    peerValid, peerEmpty, beaconValid, beaconEmpty, pinned, associated⟩ := opened
  have serverEq : server' = server := Option.some.inj (serverAt'.symm.trans serverAt)
  subst serverEq
  have peerEq : peer' = peer := Option.some.inj (peerAt'.symm.trans peerAt)
  subst peerEq
  have ownerEq : owner' = owner := Option.some.inj (ownerAt'.symm.trans ownerAt)
  subst ownerEq
  obtain ⟨shellEq, kernelEq⟩ := established_inj (Option.some.inj (kernelAt'.symm.trans kernelAt))
  subst shellEq
  subst kernelEq
  refine ⟨server', peer', owner', shell', kernel', serverAt, peerAt, ownerAt, kernelAt, shellKey, pinned, associated, ?_⟩
  cases direction with
  | beaconToServer =>
      refine ⟨peerValid, peerEmpty, by rw [serverReceive]; rfl, pairedSend, ?_⟩
      rw [beaconSend, serverReceive]
      rfl
  | serverToBeacon =>
      refine ⟨beaconValid, beaconEmpty, by rw [beaconReceive]; rfl, pairedReceive.symm, ?_⟩
      rw [serverSend, beaconReceive]
      rfl

private theorem not_max (sequence : U64) (offset : Nat) (small : sequence.val = offset) (bound : offset ≤ 100) :
    sequence ≠ core.num.U64.MAX := by
  have maxValue : (core.num.U64.MAX : U64).val = 18446744073709551615 := rfl
  intro exhausted
  rw [exhausted, maxValue] at small
  omega

private theorem progress_chain (hmac : HmacSha512) (before after : ConcreteRatchetKernel) (message : RawCtxSourceSend.Encrypted)
    (progress : Progress hmac before after message) (ahead : Nat) (origin : RatchetChain)
    (chain : before.refined.send_chain = (step (execute hmac))^[ahead] origin) :
    after.refined.send_chain = (step (execute hmac))^[ahead + 1] origin := by
  rw [progress.2.2.1, Function.iterate_succ_apply', ← chain]
  rfl

private theorem progress_counter (hmac : HmacSha512) (before after : ConcreteRatchetKernel) (message : RawCtxSourceSend.Encrypted)
    (progress : Progress hmac before after message) (ahead base : Nat)
    (counter : before.refined.control.send_sequence.val = base + ahead) :
    after.refined.control.send_sequence.val = base + (ahead + 1) := by
  rw [progress.2.1, progress.1, counter]
  omega

/-- One actual typed Beacon send by owner `0` advances the Beacon-to-Server session by one and leaves the Server peer untouched. -/
theorem beacon_send_session (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (ahead : Nat) (bound : ahead ≤ 50)
    (before : Native n) (session : Session hmac .beaconToServer ahead before) (previous : Unit)
    (sent : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (sending : sent ∈ support (((implementation sharedTag hmac created owned (.inr (.beaconSend 0 plaintext))).run before).run previous)) :
    Session hmac .beaconToServer (ahead + 1) sent.1.2 := by
  obtain ⟨server, peer, owner, shell, kernel, serverAt, peerAt, ownerAt, kernelAt, shellKey, pinned, associated,
    valid, empty, receive, chain, counter⟩ := session
  have available := not_max kernel.refined.control.send_sequence ahead (by rw [counter, receive]; omega) (by omega)
  obtain ⟨message, current, _returned, installed, _key, progress, beacons, _pool, serverKept⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_native_step sharedTag hmac created owned plaintext
      nonempty small 0 before owner ownerAt shell kernel kernelAt available previous sent sending
  refine ⟨server, peer, owner, shell, current, serverKept.trans serverAt, peerAt, by rw [beacons]; exact ownerAt, installed,
    shellKey, pinned, associated, valid, empty, receive, progress_chain hmac kernel current message progress ahead _ chain, ?_⟩
  exact progress_counter hmac kernel current message progress ahead _ counter

/-- The World Server step keeps the Server's sender ID. -/
theorem server_step_sender (sharedTag : RootOutput) (hmac : HmacSha512) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : PqxdhRecordLiftWorld.State n) (server : PqxdhRecordLiftWorld.Server) (selected : before.server = some server)
    (previous : Unit) (result : (RawCtxServerMixed.SourceSpec.Range query × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame
      route query).run before).run previous)) :
    ∃ records, result.1.2.server = some { server with records := records } := by
  change result ∈ support ((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame
    route query before).run previous) at supported
  unfold RegistrationNativePlatformOrdinaryWorld.serverStep at supported
  rw [selected] at supported
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, _called, rfl⟩ := supported
  exact ⟨_, rfl⟩

/-- One actual typed Server send keeps the Server's sender ID. -/
theorem server_send_sender (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (kid : U64) (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20)
    (before : Native n) (server : PqxdhRecordLiftWorld.Server) (selected : before.server.world.world.1.server = some server)
    (peer : RawCtxServerRouting.Peer (Std.Array U8 151#usize)) (found : server.records.server.peers kid = some peer)
    (previous : Unit) (sent : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (sending : sent ∈ support (((implementation sharedTag hmac created owned (.inr (.serverSend kid plaintext))).run before).run previous)) :
    ∃ current, sent.1.2.server.world.world.1.server = some current ∧ current.sender = server.sender := by
  obtain ⟨world, called, sentEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_send_lower sharedTag hmac created
      owned kid plaintext small before server selected peer found previous sent sending
  obtain ⟨records, installed⟩ := server_step_sender sharedTag hmac _ _ server selected previous world called
  subst sentEq
  exact ⟨_, installed, rfl⟩

/-- One actual typed Server send by peer `1` advances the Server-to-Beacon session by one and leaves the Beacon untouched. -/
theorem server_send_session (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (ahead : Nat) (bound : ahead ≤ 50)
    (before : Native n) (session : Session hmac .serverToBeacon ahead before) (previous : Unit)
    (sent : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (sending : sent ∈ support (((implementation sharedTag hmac created owned (.inr (.serverSend 1#u64 plaintext))).run before).run previous)) :
    Session hmac .serverToBeacon (ahead + 1) sent.1.2 := by
  obtain ⟨server, peer, owner, shell, kernel, serverAt, peerAt, ownerAt, kernelAt, shellKey, pinned, associated,
    valid, empty, receive, chain, counter⟩ := session
  have available := not_max peer.kernel.refined.control.send_sequence (1 + ahead) (by rw [counter, receive]) (by omega)
  obtain ⟨message, currentServer, currentPeer, _returned, installed, found, _key, progress, _identity, metadata, beacons,
    _pool, owners⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_native_step sharedTag hmac created owned plaintext
      nonempty small 1#u64 before server serverAt peer peerAt available previous sent sending
  obtain ⟨keptServer, keptAt, sender⟩ := server_send_sender sharedTag hmac created owned 1#u64 plaintext small before server
    serverAt peer peerAt previous sent sending
  have sameServer : keptServer = currentServer := Option.some.inj (keptAt.symm.trans installed)
  subst sameServer
  refine ⟨keptServer, currentPeer, owner, shell, kernel, installed, found, by rw [beacons]; exact ownerAt,
    by rw [owners]; exact kernelAt, shellKey, sender.trans pinned, by rw [metadata]; exact associated,
    valid, empty, receive, progress_chain hmac peer.kernel currentPeer.kernel message progress ahead _ chain, ?_⟩
  exact progress_counter hmac peer.kernel currentPeer.kernel message progress ahead _ counter

/-- An actual typed primitive coin keeps the session. -/
theorem coin_session (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (direction : Direction) (ahead : Nat) (size : Nat) (reply : Fin (size + 1))
    (before after : Native n) (session : Session hmac direction ahead before) (previous next : Unit)
    (supported : ((reply, after), next) ∈ support
      (((implementation sharedTag hmac created owned (.inl size)).run before).run previous)) :
    Session hmac direction ahead after := by
  obtain ⟨counts, rfl⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin.coin_frame sharedTag hmac created owned
    size reply before after previous next supported
  exact session

/-- Every actual typed loop of Beacon sends by owner `0` advances the Beacon-to-Server session by its length. -/
theorem beacon_loop_session (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (ahead : Nat)
    (before : Native n) (session : Session hmac .beaconToServer ahead before) (count : Nat) (bound : ahead + count ≤ 50)
    (result : Option RawCtxSourceSend.Encrypted × (Native n × Unit))
    (supported : result ∈ support ((simulateQ (actual sharedTag hmac created owned) (beaconLoop 0 plaintext count)).run (before, ()))) :
    Session hmac .beaconToServer (ahead + count) result.2.1 := by
  induction count generalizing result with
  | zero =>
    simp only [beaconLoop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact session
  | succ count ih =>
    simp only [beaconLoop, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨prior, reached, called⟩ := supported
    have earlier := ih (by omega) prior reached
    simp only [actual, StateT.run, support_map] at called
    obtain ⟨packet, sent, same⟩ := called
    cases same
    exact beacon_send_session sharedTag hmac created owned plaintext nonempty small (ahead + count) (by omega) prior.2.1 earlier
      prior.2.2 packet sent

/-- Every actual typed loop of Server sends by peer `1` advances the Server-to-Beacon session by its length. -/
theorem server_loop_session (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (ahead : Nat)
    (before : Native n) (session : Session hmac .serverToBeacon ahead before) (count : Nat) (bound : ahead + count ≤ 50)
    (result : Option RawCtxSourceSend.Encrypted × (Native n × Unit))
    (supported : result ∈ support ((simulateQ (actual sharedTag hmac created owned) (serverLoop 1#u64 plaintext count)).run (before, ()))) :
    Session hmac .serverToBeacon (ahead + count) result.2.1 := by
  induction count generalizing result with
  | zero =>
    simp only [serverLoop, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact session
  | succ count ih =>
    simp only [serverLoop, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨prior, reached, called⟩ := supported
    have earlier := ih (by omega) prior reached
    simp only [actual, StateT.run, support_map] at called
    obtain ⟨packet, sent, same⟩ := called
    cases same
    exact server_send_session sharedTag hmac created owned plaintext nonempty small (ahead + count) (by omega) prior.2.1 earlier
      prior.2.2 packet sent

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.Directed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.Directed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.Session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.Session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.Opened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.Opened

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.session_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.session_base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.beacon_send_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.beacon_send_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_step_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_step_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_send_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_send_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_send_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_send_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.coin_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.coin_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.beacon_loop_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.beacon_loop_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_loop_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession.server_loop_session

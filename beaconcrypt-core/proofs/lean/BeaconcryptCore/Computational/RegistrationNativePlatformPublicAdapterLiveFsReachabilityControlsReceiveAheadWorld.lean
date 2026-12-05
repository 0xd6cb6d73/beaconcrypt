-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend
/-! The actual tagged control's World raw-receive steps of the Server and of an established Beacon owner. A raw delivery is routed by the frame's sender field to a stored Server peer, or delivered to the selected Beacon owner, and runs the owner receive of the control's mixed backend. Whenever the delivery is accepted (a plaintext is returned) and the decoded frame lies at most 50 positions after the receiver's counter, with an empty skipped-key cache before, the reinstalled receiver kernel holds every skipped sequence with its message key relative to the old receive chain. The Server keeps the peer's identity and associated data and every Beacon owner; the Beacon keeps its lifecycle shell and the whole Server. These hold for every shared KEM tag and HMAC of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (keyAt)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute owner_raw_skipped)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner (backend)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
local notation "setup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
private abbrev AD := Std.Array U8 151#usize
private abbrev Peer := RawCtxServerRouting.Peer AD
variable {n : Nat} {Reader Response : Type}

/-- The kernel facts a receive-ahead delivery establishes on the receiver: every skipped sequence holds its relative message key. -/
def Skipped (hmac : HmacSha512) (entry after : ConcreteRatchetKernel) (target : U64) : Prop :=
  ∀ sequence : U64, entry.refined.control.receive_sequence.val < sequence.val → sequence.val < target.val →
    RawCtxProtocolReveals.skippedKey after sequence =
      .Some (keyAt (execute hmac) entry.refined.receive_chain (sequence.val - entry.refined.control.receive_sequence.val - 1))

private theorem logged_support {S X : Type}
    (run : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (work : OracleComp RawCtxMixedOwner.NativeSpec X) (before : S)
    (result : (X × List PqxdhDeploymentNative.Frame) × S)
    (supported : result ∈ support ((simulateQ run (PqxdhDeploymentNative.logged work)).run before)) :
    (result.1.1, result.2) ∈ support ((simulateQ run work).run before) := by
  have erased := congrArg (fun program => (simulateQ run program).run before)
    (PqxdhDeploymentNative.logged_forget work [])
  simp only [simulateQ_map, StateT.run_map] at erased
  rw [← erased, support_map]
  exact ⟨result, supported, rfl⟩

private theorem map_apply {S A B : Type} (observe : A → B) (work : StateT S ProbComp A) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The Server route of an accepted raw delivery stores the receive-ahead kernel on the routed peer. -/
theorem server_route_raw (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : Unit → U64) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (bytes : Pqxdh.Bytes) (kid : U64) (routed : route bytes = some kid) (state : RawCtxServerRouting.State Unit AD)
    (peer : Peer) (found : state.server.peers kid = some peer) (frame : RawCtxReceive.DecodedFrame) (decoded : read bytes = some frame)
    (valid : refined.ValidRefined peer.kernel.refined) (empty : peer.kernel.refined.control.receive_cache.len.val = 0)
    (future : peer.kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - peer.kernel.refined.control.receive_sequence.val - 1 ≤ 50) (before : Primitive)
    (result : ((core.option.Option RawCtxWholeOwner.Decrypted × RawCtxServerRouting.State Unit AD) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes sender route read
        (.inr bytes)).run state))).run before))
    (decrypted : RawCtxWholeOwner.Decrypted) (accepted : result.1.1.1 = .Some decrypted) :
    ∃ current, result.1.1.2.server.peers kid = some current ∧ current.identity = peer.identity ∧
      current.metadata = peer.metadata ∧ Skipped hmac peer.kernel current.kernel frame.sequence := by
  simp only [MldsaServerRouting.handler, StateT.run, MldsaServerRouting.receive, routed, found, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨_sender, _ad, skipped⟩ := owner_raw_skipped hmac codec 0#u64 read bytes
    ⟨MldsaServerRouting.selected PqxdhRefinement.absBytes kid peer, state.rawAttempts⟩ frame decoded valid empty future gap
    before (actual.1.1, actual.2) (logged_support _ _ _ _ called) decrypted accepted
  refine ⟨{peer with kernel := actual.1.1.2.owner.kernel}, ?_, rfl, rfl, skipped⟩
  simpa only [Prod.map] using RawCtxServerRouting.putPeer_selected state.server kid peer actual.1.1.2.owner.kernel

/-- The established Beacon route of an accepted raw delivery stores the receive-ahead kernel under the same shell. -/
theorem beacon_route_raw (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel) (rawAttempts : Nat) (frame : RawCtxReceive.DecodedFrame) (decoded : read bytes = some frame)
    (valid : refined.ValidRefined kernel.refined) (empty : kernel.refined.control.receive_cache.len.val = 0)
    (future : kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - kernel.refined.control.receive_sequence.val - 1 ≤ 50) (before : Primitive)
    (result : ((core.option.Option RawCtxWholeOwner.Decrypted × PqxdhRecordLiftBeacon.State) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read (.inr bytes)).run
        ⟨.established shell kernel, rawAttempts⟩))).run before))
    (decrypted : RawCtxWholeOwner.Decrypted) (accepted : result.1.1.1 = .Some decrypted) :
    ∃ current, result.1.1.2.phase = .established shell current ∧ Skipped hmac kernel current frame.sequence := by
  simp only [PqxdhRecordLiftBeacon.handler, StateT.run, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  obtain ⟨_sender, _ad, skipped⟩ := owner_raw_skipped hmac codec shell.identityKeyId read bytes
    ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩, rawAttempts⟩
    frame decoded valid empty future gap before (actual.1.1, actual.2) (logged_support _ _ _ _ called) decrypted accepted
  exact ⟨actual.1.1.2.owner.kernel, rfl, skipped⟩

private theorem tagged_server_raw (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) (bytes : Pqxdh.Bytes) :
    RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame route (.inr bytes) =
      RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (setup hmac) codec reserveFrame route (.inr bytes) := rfl

private theorem tagged_beacon_raw (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (owner : Nat) (bytes : Pqxdh.Bytes) :
    RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame owner (.inr bytes) =
      RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (setup hmac) codec reserveFrame owner (.inr bytes) := rfl

/-- The actual tagged Server World raw step: an accepted receive-ahead delivery routed to a stored peer installs the skipped keys on that peer and keeps every Beacon owner. -/
theorem server_raw (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (bytes : Pqxdh.Bytes) (kid : U64) (routed : route bytes = some kid)
    (before : PqxdhRecordLiftWorld.State n) (selectedServer : PqxdhRecordLiftWorld.Server)
    (selected : before.server = some selectedServer) (peer : Peer) (found : selectedServer.records.server.peers kid = some peer)
    (frame : RawCtxReceive.DecodedFrame) (decoded : codec.frameRead bytes = some frame)
    (valid : refined.ValidRefined peer.kernel.refined) (empty : peer.kernel.refined.control.receive_cache.len.val = 0)
    (future : peer.kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - peer.kernel.refined.control.receive_sequence.val - 1 ≤ 50) (previous : Unit)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr bytes)).run before).run previous))
    (decrypted : RawCtxWholeOwner.Decrypted) (accepted : result.1.1 = .Some decrypted) :
    ∃ currentServer currentPeer, result.1.2.server = some currentServer ∧
      currentServer.records.server.peers kid = some currentPeer ∧ currentPeer.identity = peer.identity ∧
      currentPeer.metadata = peer.metadata ∧ Skipped hmac peer.kernel currentPeer.kernel frame.sequence ∧
      result.1.2.owners = before.owners := by
  rw [tagged_server_raw] at supported
  simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
  change result ∈ support ((do
    let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
      (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
        (fun _ => selectedServer.sender) route codec.frameRead (.inr bytes)).run selectedServer.records))).run before.primitive).run previous
    pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag (.inr bytes)) performed.1.1.2
      {before with server := some {selectedServer with records := performed.1.1.1.2}, primitive := performed.1.2}), performed.2)) : ProbComp _) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨performed, called, same⟩ := supported
  cases same
  have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
          (fun _ => selectedServer.sender) route codec.frameRead (.inr bytes)).run selectedServer.records))).run
            (before.primitive, previous)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨performed, called, rfl⟩
  obtain ⟨current, stored, identity, metadata, skipped⟩ :=
    server_route_raw hmac codec (fun _ => selectedServer.sender) route codec.frameRead bytes kid routed selectedServer.records
      peer found frame decoded valid empty future gap (before.primitive, previous) (performed.1.1, (performed.1.2, performed.2))
      actual decrypted accepted
  exact ⟨{selectedServer with records := performed.1.1.1.2}, current, rfl, stored, identity, metadata, skipped, rfl⟩

/-- The actual tagged Beacon World raw step: an accepted receive-ahead delivery to an established owner installs the skipped keys under the same shell and keeps the whole Server. -/
theorem beacon_raw (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bytes : Pqxdh.Bytes) (owner : Nat) (before : PqxdhRecordLiftWorld.State n) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel) (selected : before.owners[owner]? = some (.established shell kernel))
    (frame : RawCtxReceive.DecodedFrame) (decoded : codec.frameRead bytes = some frame)
    (valid : refined.ValidRefined kernel.refined) (empty : kernel.refined.control.receive_cache.len.val = 0)
    (future : kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - kernel.refined.control.receive_sequence.val - 1 ≤ 50) (previous : Unit)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame owner
      (.inr bytes)).run before).run previous))
    (decrypted : RawCtxWholeOwner.Decrypted) (accepted : result.1.1 = .Some decrypted) :
    ∃ current, result.1.2.owners[owner]? = some (.established shell current) ∧ Skipped hmac kernel current frame.sequence ∧
      result.1.2.server = before.server := by
  rw [tagged_beacon_raw] at supported
  simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
  change result ∈ support ((do
    let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inr bytes)).run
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
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inr bytes)).run
          ⟨.established shell kernel, before.ownerRaw owner⟩))).run (before.primitive, previous)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨performed, called, rfl⟩
  obtain ⟨current, phase, skipped⟩ := beacon_route_raw hmac codec codec.frameRead bytes shell kernel (before.ownerRaw owner)
    frame decoded valid empty future gap (before.primitive, previous) (performed.1.1, (performed.1.2, performed.2)) actual
    decrypted accepted
  refine ⟨current, ?_, skipped, rfl⟩
  change (before.owners.set owner performed.1.1.1.2.phase)[owner]? = some (.established shell current)
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, phase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.Skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.Skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.server_route_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.server_route_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.beacon_route_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.beacon_route_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.server_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.server_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.beacon_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld.beacon_raw

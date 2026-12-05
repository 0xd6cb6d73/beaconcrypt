-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld
/-! The actual tagged control's World raw-receive steps accept a well-framed receive-ahead delivery and install the skipped keys. For the Server, the frame's sender field routes to a stored peer and equals that peer's key ID; for an established Beacon owner, the frame's sender field equals the Server identity key ID pinned in the owner's shell. In both cases the frame carries a nonempty body, the zero tag and a digest that the shared commitment cache holds for the receiver's recomputed preimage, and the frame's sequence lies at most 50 positions after the receiver's counter with an empty skipped-key cache. Then every reached outcome returns the body, and the receiver's new kernel holds every skipped sequence with its message key relative to the old receive chain. These hold for every shared KEM tag and HMAC of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadAccept (receiverPreimage owner_raw_accepts)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorld (Skipped server_raw beacon_raw)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner (backend)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
local notation "setup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
private abbrev AD := Std.Array U8 151#usize
private abbrev Peer := RawCtxServerRouting.Peer AD
variable {n : Nat} {Reader Response : Type}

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

private theorem payload_long (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) (nonempty : body ≠ []) :
    80 < (body ++ List.replicate 16 0 ++ digest.toList).length := by
  have positive : 0 < body.length := List.length_pos_iff.mpr nonempty
  simp only [List.length_append, List.length_replicate, List.Vector.toList_length]
  omega

/-- The Server route accepts a well-framed receive-ahead delivery routed to a stored peer. -/
theorem server_route_accepts (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : Unit → U64) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (bytes : Pqxdh.Bytes) (nonemptyBytes : bytes.isEmpty = false) (kid : U64) (routed : route bytes = some kid)
    (state : RawCtxServerRouting.State Unit AD)
    (peer : Peer) (found : state.server.peers kid = some peer) (frame : RawCtxReceive.DecodedFrame) (decoded : read bytes = some frame)
    (senderEq : frame.sender = kid)
    (valid : refined.ValidRefined peer.kernel.refined) (empty : peer.kernel.refined.control.receive_cache.len.val = 0)
    (future : peer.kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - peer.kernel.refined.control.receive_sequence.val - 1 ≤ 50)
    (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) (nonempty : body ≠ [])
    (payload : frame.payload = body ++ List.replicate 16 0 ++ digest.toList) (before : Primitive)
    (cached : before.1.2 ((), receiverPreimage hmac peer.kernel.refined.receive_chain peer.kernel.refined.control.receive_sequence
      (PqxdhRefinement.absBytes peer.metadata) frame.sequence frame.sender) = some digest)
    (result : ((core.option.Option RawCtxWholeOwner.Decrypted × RawCtxServerRouting.State Unit AD) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes sender route read
        (.inr bytes)).run state))).run before)) :
    result.1.1.1 = .Some ⟨body, frame.sender, frame.sequence⟩ := by
  simp only [MldsaServerRouting.handler, StateT.run, MldsaServerRouting.receive, routed, found, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact owner_raw_accepts hmac codec 0#u64 read bytes
    ⟨MldsaServerRouting.selected PqxdhRefinement.absBytes kid peer, state.rawAttempts⟩ nonemptyBytes frame decoded
    ⟨senderEq, by rw [payload]; exact payload_long body digest nonempty, by simp [MldsaServerRouting.selected]⟩
    valid empty future gap body digest nonempty payload before cached (actual.1.1, actual.2) (logged_support _ _ _ _ called)

/-- The established Beacon route accepts a well-framed receive-ahead delivery whose sender is the pinned Server key ID. -/
theorem beacon_route_accepts (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes) (nonemptyBytes : bytes.isEmpty = false)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel) (rawAttempts : Nat)
    (frame : RawCtxReceive.DecodedFrame) (decoded : read bytes = some frame)
    (senderEq : frame.sender = shell.control.server_binding.identity_key_id)
    (valid : refined.ValidRefined kernel.refined) (empty : kernel.refined.control.receive_cache.len.val = 0)
    (future : kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - kernel.refined.control.receive_sequence.val - 1 ≤ 50)
    (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) (nonempty : body ≠ [])
    (payload : frame.payload = body ++ List.replicate 16 0 ++ digest.toList) (before : Primitive)
    (cached : before.1.2 ((), receiverPreimage hmac kernel.refined.receive_chain kernel.refined.control.receive_sequence
      (PqxdhRefinement.absBytes shell.associatedData) frame.sequence frame.sender) = some digest)
    (result : ((core.option.Option RawCtxWholeOwner.Decrypted × PqxdhRecordLiftBeacon.State) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read (.inr bytes)).run
        ⟨.established shell kernel, rawAttempts⟩))).run before)) :
    result.1.1.1 = .Some ⟨body, frame.sender, frame.sequence⟩ := by
  simp only [PqxdhRecordLiftBeacon.handler, StateT.run, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact owner_raw_accepts hmac codec shell.identityKeyId read bytes
    ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩, rawAttempts⟩
    nonemptyBytes frame decoded ⟨senderEq, by rw [payload]; exact payload_long body digest nonempty, by simp⟩
    valid empty future gap body digest nonempty payload before cached (actual.1.1, actual.2) (logged_support _ _ _ _ called)

private theorem tagged_server_raw (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) (bytes : Pqxdh.Bytes) :
    RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame route (.inr bytes) =
      RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (setup hmac) codec reserveFrame route (.inr bytes) := rfl

private theorem tagged_beacon_raw (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (owner : Nat) (bytes : Pqxdh.Bytes) :
    RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame owner (.inr bytes) =
      RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (setup hmac) codec reserveFrame owner (.inr bytes) := rfl

/-- The actual tagged Server World raw step accepts a well-framed receive-ahead delivery for a stored peer and installs its skipped keys. -/
theorem server_raw_accepts (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (bytes : Pqxdh.Bytes) (nonemptyBytes : bytes.isEmpty = false)
    (kid : U64) (routed : route bytes = some kid)
    (before : PqxdhRecordLiftWorld.State n) (selectedServer : PqxdhRecordLiftWorld.Server)
    (selected : before.server = some selectedServer) (peer : Peer) (found : selectedServer.records.server.peers kid = some peer)
    (frame : RawCtxReceive.DecodedFrame) (decoded : codec.frameRead bytes = some frame) (senderEq : frame.sender = kid)
    (valid : refined.ValidRefined peer.kernel.refined) (empty : peer.kernel.refined.control.receive_cache.len.val = 0)
    (future : peer.kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - peer.kernel.refined.control.receive_sequence.val - 1 ≤ 50)
    (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) (nonempty : body ≠ [])
    (payload : frame.payload = body ++ List.replicate 16 0 ++ digest.toList)
    (cached : before.primitive.2 ((), receiverPreimage hmac peer.kernel.refined.receive_chain peer.kernel.refined.control.receive_sequence
      (PqxdhRefinement.absBytes peer.metadata) frame.sequence frame.sender) = some digest) (previous : Unit)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inr bytes)).run before).run previous)) :
    result.1.1 = .Some ⟨body, frame.sender, frame.sequence⟩ ∧
    ∃ currentServer currentPeer, result.1.2.server = some currentServer ∧
      currentServer.records.server.peers kid = some currentPeer ∧ currentPeer.identity = peer.identity ∧
      currentPeer.metadata = peer.metadata ∧ Skipped hmac peer.kernel currentPeer.kernel frame.sequence ∧
      result.1.2.owners = before.owners := by
  have accepted : result.1.1 = .Some ⟨body, frame.sender, frame.sequence⟩ := by
    have original := supported
    rw [tagged_server_raw] at original
    simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at original
    change result ∈ support ((do
      let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
          (fun _ => selectedServer.sender) route codec.frameRead (.inr bytes)).run selectedServer.records))).run before.primitive).run previous
      pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag (.inr bytes)) performed.1.1.2
        {before with server := some {selectedServer with records := performed.1.1.1.2}, primitive := performed.1.2}), performed.2)) : ProbComp _) at original
    simp only [mem_support_bind_iff, mem_support_pure_iff] at original
    obtain ⟨performed, called, same⟩ := original
    cases same
    have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT
          (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
            (fun _ => selectedServer.sender) route codec.frameRead (.inr bytes)).run selectedServer.records))).run
              (before.primitive, previous)) := by
      rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
      exact ⟨performed, called, rfl⟩
    exact server_route_accepts hmac codec (fun _ => selectedServer.sender) route codec.frameRead bytes nonemptyBytes kid routed
      selectedServer.records peer found frame decoded senderEq valid empty future gap body digest nonempty payload
      (before.primitive, previous) cached (performed.1.1, (performed.1.2, performed.2)) actual
  exact ⟨accepted, server_raw sharedTag hmac codec route bytes kid routed before selectedServer selected peer found frame decoded
    valid empty future gap previous result supported _ accepted⟩

/-- The actual tagged Beacon World raw step accepts a well-framed receive-ahead delivery from the pinned Server and installs its skipped keys. -/
theorem beacon_raw_accepts (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bytes : Pqxdh.Bytes) (nonemptyBytes : bytes.isEmpty = false) (owner : Nat) (before : PqxdhRecordLiftWorld.State n)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel)
    (selected : before.owners[owner]? = some (.established shell kernel))
    (frame : RawCtxReceive.DecodedFrame) (decoded : codec.frameRead bytes = some frame)
    (senderEq : frame.sender = shell.control.server_binding.identity_key_id)
    (valid : refined.ValidRefined kernel.refined) (empty : kernel.refined.control.receive_cache.len.val = 0)
    (future : kernel.refined.control.receive_sequence.val < frame.sequence.val)
    (gap : frame.sequence.val - kernel.refined.control.receive_sequence.val - 1 ≤ 50)
    (body : Pqxdh.Bytes) (digest : CtxRomAuth.CtxDigest) (nonempty : body ≠ [])
    (payload : frame.payload = body ++ List.replicate 16 0 ++ digest.toList)
    (cached : before.primitive.2 ((), receiverPreimage hmac kernel.refined.receive_chain kernel.refined.control.receive_sequence
      (PqxdhRefinement.absBytes shell.associatedData) frame.sequence frame.sender) = some digest) (previous : Unit)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame owner
      (.inr bytes)).run before).run previous)) :
    result.1.1 = .Some ⟨body, frame.sender, frame.sequence⟩ ∧
    ∃ current, result.1.2.owners[owner]? = some (.established shell current) ∧ Skipped hmac kernel current frame.sequence ∧
      result.1.2.server = before.server := by
  have accepted : result.1.1 = .Some ⟨body, frame.sender, frame.sequence⟩ := by
    have original := supported
    rw [tagged_beacon_raw] at original
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at original
    change result ∈ support ((do
      let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inr bytes)).run
          ⟨.established shell kernel, before.ownerRaw owner⟩))).run before.primitive).run previous
      pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) performed.1.1.2
        {before with owners := before.owners.set owner performed.1.1.1.2.phase
                     ownerRaw := Function.update before.ownerRaw owner performed.1.1.1.2.rawAttempts
                     primitive := performed.1.2}), performed.2)) : ProbComp _) at original
    simp only [mem_support_bind_iff, mem_support_pure_iff] at original
    obtain ⟨performed, called, same⟩ := original
    cases same
    have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT
          (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inr bytes)).run
            ⟨.established shell kernel, before.ownerRaw owner⟩))).run (before.primitive, previous)) := by
      rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
      exact ⟨performed, called, rfl⟩
    exact beacon_route_accepts hmac codec codec.frameRead bytes nonemptyBytes shell kernel (before.ownerRaw owner) frame decoded
      senderEq valid empty future gap body digest nonempty payload (before.primitive, previous) cached
      (performed.1.1, (performed.1.2, performed.2)) actual
  exact ⟨accepted, beacon_raw sharedTag hmac codec bytes owner before shell kernel selected frame decoded valid empty future gap
    previous result supported _ accepted⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.server_route_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.server_route_accepts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.beacon_route_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.beacon_route_accepts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.server_raw_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.server_raw_accepts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.beacon_raw_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadWorldAccept.beacon_raw_accepts

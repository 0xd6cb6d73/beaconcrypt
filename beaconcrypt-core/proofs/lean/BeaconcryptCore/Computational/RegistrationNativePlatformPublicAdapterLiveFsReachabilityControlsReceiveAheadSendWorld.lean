-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySend
/-! The actual tagged control's World send steps of a stored Server peer and of an established Beacon owner, with their commitment receipt. Every reached outcome returns the rendered zero-tag frame of the sender's functional message material, at the next sequence, under the sender's own ID and stored associated data, and the reached World commitment cache holds that frame's digest for exactly the sender's commitment preimage. The opposite role is untouched: a Server send keeps every Beacon owner and a Beacon send keeps the whole Server. These hold for every shared KEM tag and HMAC of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSend (Sealed send_cached)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOwner (backend send_callback)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSend (Primitive)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
local notation "setup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
private abbrev AD := Std.Array U8 151#usize
private abbrev Peer := RawCtxServerRouting.Peer AD
variable {n : Nat} {Reader Response Metadata : Type}

/-- One sealed record: the returned API value is the rendered zero-tag frame of the sender's arguments, and the cache holds its digest for the sender's preimage. -/
def Receipt (hmac : HmacSha512) (kernel : ConcreteRatchetKernel) (context : RawCtxSourceSend.SealContext)
    (message : RawCtxSourceSend.Encrypted) (cache : CtxRomAuth.CtxRO.QueryCache) : Prop :=
  ∃ args digest, Sealed hmac kernel context args ∧
    message = RawCtxSourceSend.encrypted args (CborTransport.render
      (RawCtxSourceSeal.frame args context.plaintext (List.replicate 16 0) digest.toList)) ∧
    cache ((), RawCtxSourceSeal.hashInput args (List.replicate 16 0)) = some digest

/-- The stored-owner send of the control backend returns a sealed receipt and keeps the owner's routing fields. -/
theorem owner_send_cached (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (owner : RawCtxWholeOwner.OwnerState Metadata) (nonempty : plaintext.isEmpty = false)
    (ad : owner.owner.associatedData.length = 151) (small : plaintext.length ≤ 20)
    (available : owner.owner.kernel.refined.control.send_sequence ≠ core.num.U64.MAX)
    (before : Primitive) (result : (Option RawCtxSourceSend.Encrypted × RawCtxWholeOwner.OwnerState Metadata) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      ((RawCtxMixedOwner.ownerImpl sender read (.inl plaintext)).run owner)).run before)) :
    ∃ message, result.1.1 = some message ∧
      Receipt hmac owner.owner.kernel ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩
        message result.2.1.2 := by
  let context : RawCtxSourceSend.SealContext := ⟨plaintext, owner.owner.expectedSender, sender, owner.owner.associatedData⟩
  change result ∈ support ((simulateQ (backend hmac codec)
    (simulateQ RawCtxMixedOwner.sendAdapter ((RawCtxSourceSend.sendOwner sender plaintext).run owner))).run before) at supported
  rw [← QueryImpl.simulateQ_compose] at supported
  unfold RawCtxSourceSend.sendOwner at supported
  dsimp only [StateT.run] at supported
  simp only [nonempty, Bool.false_eq_true, ite_false] at supported
  change result ∈ support ((simulateQ (backend hmac codec ∘ₛ RawCtxMixedOwner.sendAdapter) (do
    let sent ← simulateQ RawCtxSourceSend.adapter (RawCtxSourceSend.send owner.owner.kernel context)
    pure (sent.2, {owner with owner := {owner.owner with kernel := sent.1}}))).run before) at supported
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨sent, called, same⟩ := supported
  rw [← QueryImpl.simulateQ_compose, send_callback] at called
  obtain ⟨args, digest, sealed, returned, cached⟩ := send_cached hmac codec owner.owner.kernel context ad small available before sent called
  cases same
  exact ⟨_, returned, args, digest, sealed, rfl, cached⟩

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

/-- The Server route send of a stored peer returns a sealed receipt under the Server's sender ID and the peer's AD. -/
theorem server_route_cached (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (sender : Unit → U64) (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (kid : U64) (state : RawCtxServerRouting.State Unit AD)
    (peer : Peer) (found : state.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × RawCtxServerRouting.State Unit AD) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes sender route read
        (.inl (plaintext, kid))).run state))).run before)) :
    ∃ message, result.1.1.1 = some message ∧
      Receipt hmac peer.kernel ⟨plaintext, kid, sender state.server.metadata, PqxdhRefinement.absBytes peer.metadata⟩
        message result.2.1.2 := by
  simp only [MldsaServerRouting.handler, StateT.run, MldsaServerRouting.send, found, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact owner_send_cached hmac codec (sender state.server.metadata) (fun _ => none) plaintext
    ⟨MldsaServerRouting.selected PqxdhRefinement.absBytes kid peer, state.rawAttempts⟩
    nonempty (by simp [MldsaServerRouting.selected]) small available before (actual.1.1, actual.2)
    (logged_support _ _ _ _ called)

/-- The established Beacon route send returns a sealed receipt under the owner's own key ID and stored AD. -/
theorem beacon_route_cached (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel) (rawAttempts : Nat)
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (before : Primitive)
    (result : ((Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftBeacon.State) × List PqxdhDeploymentNative.Frame) × Primitive)
    (supported : result ∈ support ((simulateQ (backend hmac codec)
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read (.inl plaintext)).run
        ⟨.established shell kernel, rawAttempts⟩))).run before)) :
    ∃ message, result.1.1.1 = some message ∧
      Receipt hmac kernel ⟨plaintext, shell.control.server_binding.identity_key_id, shell.identityKeyId,
        PqxdhRefinement.absBytes shell.associatedData⟩ message result.2.1.2 := by
  simp only [PqxdhRecordLiftBeacon.handler, StateT.run, bind_pure_comp,
    PqxdhDeploymentNative.logged_map, simulateQ_map, map_apply, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact owner_send_cached hmac codec shell.identityKeyId read plaintext
    ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩, rawAttempts⟩
    nonempty (by simp) small available before (actual.1.1, actual.2) (logged_support _ _ _ _ called)

private theorem tagged_server (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (plaintext : Pqxdh.Bytes) (kid : U64) :
    RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame route (.inl (plaintext, kid)) =
      RegistrationNativePlatformOrdinaryWorld.serverStep (n := n) (setup hmac) codec reserveFrame route (.inl (plaintext, kid)) := rfl

private theorem tagged_beacon (sharedTag : RootOutput) (hmac : HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (owner : Nat) (plaintext : Pqxdh.Bytes) :
    RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (taggedSetup sharedTag hmac) codec reserveFrame owner (.inl plaintext) =
      RegistrationNativePlatformOrdinaryWorld.beaconStep (n := n) (setup hmac) codec reserveFrame owner (.inl plaintext) := rfl

/-- The actual tagged Server World send step of a stored peer leaves its sealed receipt in the World commitment cache and keeps every Beacon owner. -/
theorem server_send_cached (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (kid : U64)
    (before : PqxdhRecordLiftWorld.State n) (selectedServer : PqxdhRecordLiftWorld.Server)
    (selected : before.server = some selectedServer) (peer : Peer) (found : selectedServer.records.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (taggedSetup sharedTag hmac) codec reserveFrame route
      (.inl (plaintext, kid))).run before).run previous)) :
    ∃ message, result.1.1 = some message ∧
      Receipt hmac peer.kernel ⟨plaintext, kid, selectedServer.sender, PqxdhRefinement.absBytes peer.metadata⟩
        message result.1.2.primitive.2 ∧ result.1.2.owners = before.owners := by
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
  obtain ⟨message, returned, receipt⟩ := server_route_cached hmac codec (fun _ => selectedServer.sender) route codec.frameRead
    plaintext nonempty small kid selectedServer.records peer found available (before.primitive, previous)
    (performed.1.1, (performed.1.2, performed.2)) actual
  refine ⟨message, returned, receipt, ?_⟩
  change (PqxdhRecordLiftWorld.produce _ _ _).owners = _
  rfl

/-- The actual tagged Beacon World send step of an established owner leaves its sealed receipt in the World commitment cache and keeps the whole Server. -/
theorem beacon_send_cached (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (owner : Nat) (before : PqxdhRecordLiftWorld.State n) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel) (selected : before.owners[owner]? = some (.established shell kernel))
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (taggedSetup sharedTag hmac) codec reserveFrame owner
      (.inl plaintext)).run before).run previous)) :
    ∃ message, result.1.1 = some message ∧
      Receipt hmac kernel ⟨plaintext, shell.control.server_binding.identity_key_id, shell.identityKeyId,
        PqxdhRefinement.absBytes shell.associatedData⟩ message result.1.2.primitive.2 ∧
      result.1.2.server = before.server := by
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
  obtain ⟨message, returned, receipt⟩ := beacon_route_cached hmac codec codec.frameRead plaintext nonempty small shell kernel
    (before.ownerRaw owner) available (before.primitive, previous) (performed.1.1, (performed.1.2, performed.2)) actual
  refine ⟨message, returned, receipt, ?_⟩
  change (PqxdhRecordLiftWorld.produce _ _ _).server = _
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.Receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.Receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.owner_send_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.owner_send_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.server_route_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.server_route_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.beacon_route_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.beacon_route_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.server_send_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.server_send_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.beacon_send_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.beacon_send_cached

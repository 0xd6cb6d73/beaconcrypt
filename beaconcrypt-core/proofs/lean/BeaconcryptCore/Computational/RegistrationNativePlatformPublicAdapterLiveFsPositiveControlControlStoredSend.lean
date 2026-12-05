-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlControlChainSend
/-! Actual stored control sends retain their original routing, complete reached World/platform effects, successful reply and successor kernel. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- A stored actual Server send has joint successful support, updates its SAME peer once and preserves the physical Beacon roster and all receive fields. -/
theorem control_world_server_send_supported {n : Nat} {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : WorldH n) (previous : Unit)
    (server : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server KernelH)
    (peer : RawCtxGenericRoleStorage.Peer KernelH (Array U8 151#usize))
    (serverFound : before.server = some server) (peerFound : server.records.server.peers keyId = some peer)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : peer.kernel.send_chain = (direction, .lineage index))
    (available : peer.kernel.control.send_sequence ≠ core.num.U64.MAX) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
    ∃ actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((serverStepH (cellH (P := Unit)) (nativeBackendH setup codec
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame) route decode
        (.inl (plaintext, keyId))).run before).run previous)),
      ∃ kernel encrypted, actual.1.1 = some encrypted ∧
        actual.1.2.server = some {server with records :=
          ⟨RawCtxGenericServer.putPeer server.records.server keyId peer kernel, server.records.rawAttempts⟩} ∧
        actual.1.2.owners = before.owners ∧ actual.1.2.ownerRaw = before.ownerRaw ∧
        kernel.control.send_sequence.val = peer.kernel.control.send_sequence.val + 1 ∧
        kernel.control.receive_sequence = peer.kernel.control.receive_sequence ∧
        kernel.control.receive_cache = peer.kernel.control.receive_cache ∧
        kernel.receive_chain = peer.kernel.receive_chain ∧ kernel.receive_slots = peer.kernel.receive_slots ∧
        kernel.send_chain = (direction, .lineage (index + 1)) ∧
        encrypted.keyId = keyId ∧ encrypted.sequence = kernel.control.send_sequence := by
  dsimp only
  let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
  obtain ⟨called, member, next, receive, cache, receiveChain, slots, successor, encrypted, reply, target, sequence⟩ :=
    control_chain_send_supported codec world stop peer.kernel
      ⟨plaintext, keyId, server.sender, PqxdhRefinement.absBytes peer.metadata⟩ direction index chain available
      (by simp [PqxdhRefinement.absBytes_length]) small before.primitive (previous, [])
  let reached : WorldH n := produceH (PqxdhDeploymentNative.serverTag (.inl (plaintext, keyId))) called.2.2
    {before with server := some {server with records := ⟨RawCtxGenericServer.putPeer server.records.server keyId peer called.1.1.1, server.records.rawAttempts⟩}, primitive := called.1.2}
  refine ⟨((called.1.1.2, reached), called.2.1), ?_, called.1.1.1, encrypted,
    reply, rfl, rfl, rfl, next, receive, cache, receiveChain, slots, successor, target, sequence⟩
  rw [world_server_send_run (cellH (P := Unit)) (nativeBackendH setup codec
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame)
    route decode plaintext keyId before previous server peer serverFound peerFound nonempty,
    simulateQ_map, support_map]
  exact ⟨called, member, rfl⟩

/-- A stored physical Beacon send succeeds at its SAME slot, publishes the actual successor there, and retains the whole Server store and all receive fields. -/
theorem control_world_beacon_send_supported {n : Nat} {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (decode : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes) (owner : Nat)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH) (before : WorldH n) (previous : Unit)
    (found : before.owners[owner]? = some (.established shell kernel))
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : kernel.send_chain = (direction, .lineage index))
    (available : kernel.control.send_sequence ≠ core.num.U64.MAX) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
    ∃ actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (((beaconStepH (cellH (P := Unit)) (nativeBackendH setup codec
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame) decode owner
        (.inl plaintext)).run before).run previous)),
      ∃ nextKernel encrypted, actual.1.1 = some encrypted ∧
        actual.1.2.owners = before.owners.set owner (.established shell nextKernel) ∧
        actual.1.2.owners[owner]? = some (.established shell nextKernel) ∧
        actual.1.2.server = before.server ∧ actual.1.2.ownerRaw = before.ownerRaw ∧
        nextKernel.control.send_sequence.val = kernel.control.send_sequence.val + 1 ∧
        nextKernel.control.receive_sequence = kernel.control.receive_sequence ∧
        nextKernel.control.receive_cache = kernel.control.receive_cache ∧
        nextKernel.receive_chain = kernel.receive_chain ∧ nextKernel.receive_slots = kernel.receive_slots ∧
        nextKernel.send_chain = (direction, .lineage (index + 1)) ∧
        encrypted.keyId = shell.control.server_binding.identity_key_id ∧
        encrypted.sequence = nextKernel.control.send_sequence := by
  dsimp only
  let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
  obtain ⟨called, member, next, receive, cache, receiveChain, slots, successor, encrypted, reply, target, sequence⟩ :=
    control_chain_send_supported codec world stop kernel
      ⟨plaintext, shell.control.server_binding.identity_key_id, shell.identityKeyId, PqxdhRefinement.absBytes shell.associatedData⟩
      direction index chain available (by simp [PqxdhRefinement.absBytes_length]) small before.primitive (previous, [])
  let reached : WorldH n := produceH (PqxdhDeploymentNative.beaconTag owner) called.2.2
    {before with owners := before.owners.set owner (.established shell called.1.1.1), ownerRaw := Function.update before.ownerRaw owner (before.ownerRaw owner), primitive := called.1.2}
  refine ⟨((called.1.1.2, reached), called.2.1), ?_, called.1.1.1, encrypted,
    reply, rfl, ?_, rfl, ?_, next, receive, cache, receiveChain, slots, successor, target, sequence⟩
  · rw [world_beacon_send_run (cellH (P := Unit)) (nativeBackendH setup codec
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame)
      decode plaintext owner shell kernel before previous found nonempty, simulateQ_map, support_map]
    exact ⟨called, member, rfl⟩
  · change (before.owners.set owner (.established shell called.1.1.1))[owner]? = _
    rw [List.getElem?_set_self', found]
    rfl
  · change Function.update before.ownerRaw owner (before.ownerRaw owner) = before.ownerRaw
    simp only [Function.update_eq_self]

private theorem small_send_nextFits (plaintext sequence sender : Nat) (small : plaintext ≤ 20) :
    CborRecordWorldClient.nextFits plaintext sequence sender = true := by
  simp only [CborRecordWorldClient.nextFits, decide_eq_true_eq]
  have sequenceWidth := (CborSizing.argumentLen_bounds (sequence + 1)).2
  have senderWidth := (CborSizing.argumentLen_bounds sender).2
  have payloadWidth := (CborSizing.argumentLen_bounds (plaintext + 80)).2
  simp only [CborSizing.frameLen, CborSizing.byteStringLen, CborSizing.maxMessageSize]
  omega

private theorem small_server_refusal {n : Nat} (plaintext : Pqxdh.Bytes) (keyId : U64)
    (shell : CborRecordWorldClient.Shell) (small : plaintext.length ≤ 20) :
    CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inl (.inl (plaintext, keyId))))) shell = none := by
  cases hs : shell.server with
  | none => simp only [CborRecordWorldClient.refusal, hs]
  | some server =>
    cases hp : server.peers keyId with
    | none => simp only [CborRecordWorldClient.refusal, hs, hp]
    | some sequence =>
      simp only [CborRecordWorldClient.refusal, hs, hp,
        small_send_nextFits _ _ _ small, ite_true]

private theorem small_beacon_refusal {n : Nat} (plaintext : Pqxdh.Bytes) (owner : Nat)
    (shell : CborRecordWorldClient.Shell) (small : plaintext.length ≤ 20) :
    CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inr (owner, .inl plaintext)))) shell = none := by
  cases hs : shell.owners owner with
  | none => simp only [CborRecordWorldClient.refusal, hs]
  | some cursor =>
    simp only [CborRecordWorldClient.refusal, hs,
      small_send_nextFits _ _ _ small, ite_true]

/-- Actual H Server sends internally pass the size guard and retain the SAME successful peer update, provider/root cache, local owners and complete reached effects under the original mask. -/
theorem control_h_server_send_supported {n : Nat} {source : RegistrationNativeMldsa.Source} {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (route : RawCtxServerRouting.SenderDecoder) (plaintext : Pqxdh.Bytes) (keyId : U64)
    (before : StateH n source Unit Unit)
    (server : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server KernelH)
    (peer : RawCtxGenericRoleStorage.Peer KernelH (Array U8 151#usize))
    (serverFound : before.1.1.server.world.world.server = some server)
    (peerFound : server.records.server.peers keyId = some peer)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : peer.kernel.send_chain = (direction, .lineage index))
    (available : peer.kernel.control.send_sequence ≠ core.num.U64.MAX) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
    ∃ actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((recordH setup codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame route
        (.inl (.inl (plaintext, keyId)))).run before)),
      ∃ kernel encrypted, actual.1 = some encrypted ∧
        actual.2.1.1.server.world.world.server = some {server with records :=
          ⟨RawCtxGenericServer.putPeer server.records.server keyId peer kernel, server.records.rawAttempts⟩} ∧
        actual.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners ∧
        actual.2.1.1.server.world.world.ownerRaw = before.1.1.server.world.world.ownerRaw ∧
        actual.2.1.1.beacons = before.1.1.beacons ∧ actual.2.1.2 = before.1.2 ∧ actual.2.2 = before.2 ∧
        frontendImage actual.2 = frontendImage before ∧
        actual.2.1.1.roots = before.1.1.roots ∧ actual.2.1.1.parsedAccepts = before.1.1.parsedAccepts ∧
        kernel.control.send_sequence.val = peer.kernel.control.send_sequence.val + 1 ∧
        kernel.control.receive_sequence = peer.kernel.control.receive_sequence ∧
        kernel.control.receive_cache = peer.kernel.control.receive_cache ∧
        kernel.receive_chain = peer.kernel.receive_chain ∧ kernel.receive_slots = peer.kernel.receive_slots ∧
        kernel.send_chain = (direction, .lineage (index + 1)) ∧
        encrypted.keyId = keyId ∧ encrypted.sequence = kernel.control.send_sequence := by
  dsimp only
  let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
  obtain ⟨worldResult, member, kernel, encrypted, reply, serverAfter, ownersAfter, rawAfter,
      next, receive, cache, receiveChain, slots, successor, target, sequence⟩ :=
    control_world_server_send_supported codec world stop route codec.frameRead plaintext keyId
      before.1.1.server.world.world before.1.1.platform server peer serverFound peerFound nonempty small direction index chain available
  let reached : StateH n source Unit Unit :=
    ((maskNativeH {before.1.1 with server := {before.1.1.server with world := {before.1.1.server.world with world := worldResult.1.2}}, platform := worldResult.2}, before.1.2), before.2)
  refine ⟨(worldResult.1.1, reached), ?_, kernel, encrypted, reply, serverAfter, ownersAfter,
    rawAfter, rfl, rfl, rfl, rfl, rfl, rfl, next, receive, cache, receiveChain, slots, successor, target, sequence⟩
  rw [record_h_server_send_run setup codec
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame route plaintext keyId before,
    simulateQ_map, support_map]
  refine ⟨worldResult, ?_, rfl⟩
  have allowed := small_server_refusal (n := n) plaintext keyId (shellH before.1.1.server.world.world) small
  simp only [StateT.run, guardedRecordH, allowed, recordClientH, worldRecordH]
  exact member

/-- Actual public H Beacon sends follow the SAME saved physical slot and retain the Server store, private owner metadata and provider/root cache through both real masks and the reached rejoin. -/
theorem control_h_beacon_send_supported {n : Nat} {source : RegistrationNativeMldsa.Source} {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (route : RawCtxServerRouting.SenderDecoder) (plaintext : Pqxdh.Bytes) (owner : Nat)
    (before : StateH n source Unit Unit) (selected : RegistrationNativeBeaconFrontend.Owner source)
    (found : before.1.1.beacons[owner]? = some selected)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (physical : before.1.1.server.world.world.owners[selected.worldOwner]? = some (.established shell kernel))
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : kernel.send_chain = (direction, .lineage index))
    (available : kernel.control.send_sequence ≠ core.num.U64.MAX) :
    let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
    ∃ actual ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((recordH setup codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame route
        (.inr (owner, .inl plaintext))).run before)),
      ∃ nextKernel encrypted, actual.1 = some encrypted ∧
        actual.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners.set selected.worldOwner (.established shell nextKernel) ∧
        actual.2.1.1.server.world.world.owners[selected.worldOwner]? = some (.established shell nextKernel) ∧
        actual.2.1.1.server.world.world.server = before.1.1.server.world.world.server ∧
        actual.2.1.1.server.world.world.ownerRaw = before.1.1.server.world.world.ownerRaw ∧
        actual.2.1.1.beacons = before.1.1.beacons ∧ actual.2.1.2 = before.1.2 ∧ actual.2.2 = before.2 ∧
        frontendImage actual.2 = frontendImage before ∧
        actual.2.1.1.roots = before.1.1.roots ∧ actual.2.1.1.parsedAccepts = before.1.1.parsedAccepts ∧
        nextKernel.control.send_sequence.val = kernel.control.send_sequence.val + 1 ∧
        nextKernel.control.receive_sequence = kernel.control.receive_sequence ∧
        nextKernel.control.receive_cache = kernel.control.receive_cache ∧
        nextKernel.receive_chain = kernel.receive_chain ∧ nextKernel.receive_slots = kernel.receive_slots ∧
        nextKernel.send_chain = (direction, .lineage (index + 1)) ∧
        encrypted.keyId = shell.control.server_binding.identity_key_id ∧ encrypted.sequence = nextKernel.control.send_sequence := by
  dsimp only
  let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac
  obtain ⟨worldResult, member, nextKernel, encrypted, reply, ownersAfter, physicalAfter, serverAfter, rawAfter,
      next, receive, cache, receiveChain, slots, successor, target, sequence⟩ :=
    control_world_beacon_send_supported codec world stop codec.frameRead plaintext selected.worldOwner shell kernel
      (maskNativeH before.1.1).server.world.world (maskNativeH before.1.1).platform physical nonempty small direction index chain available
  let reached : StateH n source Unit Unit :=
    ((maskNativeH {(maskNativeH before.1.1) with server := {(maskNativeH before.1.1).server with world := {(maskNativeH before.1.1).server.world with world := worldResult.1.2}}, platform := worldResult.2}, before.1.2), before.2)
  refine ⟨(worldResult.1.1, reached), ?_, nextKernel, encrypted, reply, ownersAfter, physicalAfter,
    serverAfter, rawAfter, rfl, rfl, rfl, rfl, rfl, rfl, next, receive, cache, receiveChain, slots, successor, target, sequence⟩
  rw [record_h_beacon_send_run setup codec
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame route plaintext owner before selected found]
  let join : ((Option RawCtxSourceSend.Encrypted × WorldH n) × Unit) →
      (Option RawCtxSourceSend.Encrypted × StateH n source Unit Unit) := fun actual =>
    (actual.1.1, ((maskNativeH {(maskNativeH before.1.1) with server := {(maskNativeH before.1.1).server with world := {(maskNativeH before.1.1).server.world with world := actual.1.2}}, platform := actual.2}, before.1.2), before.2))
  change (worldResult.1.1, reached) ∈ support (simulateQ
    (CellService.impl setup.source world stop + CellService.coins)
    (join <$> (((guardedRecordH setup codec
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame route
      (.inr (selected.worldOwner, .inl plaintext))).run
      (maskNativeH before.1.1).server.world.world).run (maskNativeH before.1.1).platform)))
  have allowed := small_beacon_refusal (n := n) plaintext selected.worldOwner
    (shellH (maskNativeH before.1.1).server.world.world) small
  simp only [StateT.run, guardedRecordH, allowed, recordClientH, worldRecordH]
  rw [simulateQ_map, support_map]
  exact ⟨worldResult, member, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_world_server_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_world_server_send_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_world_beacon_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_world_beacon_send_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_h_server_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_h_server_send_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_h_beacon_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_h_beacon_send_supported

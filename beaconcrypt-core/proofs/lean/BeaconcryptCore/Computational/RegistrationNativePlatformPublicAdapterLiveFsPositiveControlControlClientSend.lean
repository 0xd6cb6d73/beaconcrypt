-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlControlStoredSend
/-! Original public Slice sends retain the same actual record callback, full client bookkeeping and reached H state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
section GenericSend
variable [AdapterSealPrimitive.Operations]

/-- A public Server Slice send runs the SAME actual record callback and returns its complete reached state with empty per-call root observations. -/
theorem public_server_send_h_run (cfg : Runtime n source P KemSK E base)
    (rootIndex parsed : Nat) (keyId : U64) (plaintext : Slice U8)
    (before : StateH n source P KemSK) :
    (lowH cfg rootIndex parsed (.inl (.inr (.serverSend keyId plaintext)))).run before =
      (fun actual => ((actual.1, []), actual.2)) <$>
        ((recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route
          (.inl (.inl (TranscriptAuthParts.absSlice plaintext, keyId)))).run before) := by
  simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand]
  change (runObservedH (simulateQ (typedH cfg rootIndex _)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.serverSend keyId (TranscriptAuthParts.absSlice plaintext))))))).run before = _
  rw [simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
  change (runObservedH (simulateQ (typedH cfg rootIndex _)
    (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.serverSend keyId (TranscriptAuthParts.absSlice plaintext))) :
      OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)))).run before = _
  rw [simulateQ_spec_query]
  exact runObservedH_lift _ _

/-- A public Beacon Slice send uses the SAME public owner route and actual record callback, preserving the complete reached state and empty root observations. -/
theorem public_beacon_send_h_run (cfg : Runtime n source P KemSK E base)
    (rootIndex parsed owner : Nat) (plaintext : Slice U8)
    (before : StateH n source P KemSK) :
    (lowH cfg rootIndex parsed (.inl (.inr (.beaconSend owner plaintext)))).run before =
      (fun actual => ((actual.1, []), actual.2)) <$>
        ((recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route
          (.inr (owner, .inl (TranscriptAuthParts.absSlice plaintext)))).run before) := by
  simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand]
  change (runObservedH (simulateQ (typedH cfg rootIndex _)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativeInterface.Spec.query (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext))))))).run before = _
  rw [simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
  change (runObservedH (simulateQ (typedH cfg rootIndex _)
    (RegistrationNativeRawAdapter.TypedSpec.query (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext))) :
      OracleComp RegistrationNativeRawAdapter.TypedSpec (Option RawCtxSourceSend.Encrypted)))).run before = _
  rw [simulateQ_spec_query]
  exact runObservedH_lift _ _

/-- The original ordinary Server command lifts SAME actual record support at its real masked view into the full client/ledger/H result. -/
theorem ordinary_server_send_h_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (keyId : U64) (plaintext : Slice U8) (client : StateG CellService.Handle source KemSK)
    (before : StateH n source P KemSK) (actual : Option RawCtxSourceSend.Encrypted × StateH n source P KemSK)
    (member : actual ∈ support (simulateQ cells
      ((recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route
        (.inl (.inl (TranscriptAuthParts.absSlice plaintext, keyId)))).run
          ((maskNativeH before.1.1, before.1.2), before.2)))) :
    (actual.1, (ordinaryAfterH (.serverSend keyId plaintext) actual.1 [] before client, actual.2)) ∈
      support (simulateQ cells
        ((ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.serverSend keyId plaintext))).run
          (client, before))) := by
  apply client_ordinary_h_supported cfg cells rootIndex target serverKid bounds refused
    (.serverSend keyId plaintext) client before ((actual.1, []), actual.2)
  rw [public_server_send_h_run]
  let called : OracleComp CellSpec (Option RawCtxSourceSend.Encrypted × StateH n source P KemSK) :=
    (recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route
      (.inl (.inl (TranscriptAuthParts.absSlice plaintext, keyId)))).run ((maskNativeH before.1.1, before.1.2), before.2)
  change ((actual.1, []), actual.2) ∈ support (simulateQ cells
    ((fun value : Option RawCtxSourceSend.Encrypted × StateH n source P KemSK => ((value.1, []), value.2)) <$> called))
  rw [simulateQ_map, support_map]
  exact ⟨actual, member, rfl⟩

/-- The original ordinary Beacon command retains SAME successful or refused record result and full client/ledger/H state after its actual public view. -/
theorem ordinary_beacon_send_h_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (owner : Nat) (plaintext : Slice U8) (client : StateG CellService.Handle source KemSK)
    (before : StateH n source P KemSK) (actual : Option RawCtxSourceSend.Encrypted × StateH n source P KemSK)
    (member : actual ∈ support (simulateQ cells
      ((recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route
        (.inr (owner, .inl (TranscriptAuthParts.absSlice plaintext)))).run
          ((maskNativeH before.1.1, before.1.2), before.2)))) :
    (actual.1, (ordinaryAfterH (.beaconSend owner plaintext) actual.1 [] before client, actual.2)) ∈
      support (simulateQ cells
        ((ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.beaconSend owner plaintext))).run
          (client, before))) := by
  apply client_ordinary_h_supported cfg cells rootIndex target serverKid bounds refused
    (.beaconSend owner plaintext) client before ((actual.1, []), actual.2)
  rw [public_beacon_send_h_run]
  let called : OracleComp CellSpec (Option RawCtxSourceSend.Encrypted × StateH n source P KemSK) :=
    (recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route
      (.inr (owner, .inl (TranscriptAuthParts.absSlice plaintext)))).run ((maskNativeH before.1.1, before.1.2), before.2)
  change ((actual.1, []), actual.2) ∈ support (simulateQ cells
    ((fun value : Option RawCtxSourceSend.Encrypted × StateH n source P KemSK => ((value.1, []), value.2)) <$> called))
  rw [simulateQ_map, support_map]
  exact ⟨actual, member, rfl⟩

omit [AdapterSealPrimitive.Operations] in
/-- Ordinary Server send bookkeeping appends the actual full reply, ticks only the disclosure position, and retains roots, snapshots, disclosure observations and stop flag. -/
theorem ordinary_server_send_after (keyId : U64) (plaintext : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) (before : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) :
    ordinaryAfterH (.serverSend keyId plaintext) reply [] before client =
      ⟨RegistrationNativeLedger.record client.ledger
          ⟨.inl (.inr (.serverSend keyId (TranscriptAuthParts.absSlice plaintext))), reply⟩,
        client.roots, client.snapshots, RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history,
        client.flag⟩ := rfl

omit [AdapterSealPrimitive.Operations] in
/-- Ordinary Beacon send bookkeeping retains the original full-reply ledger, root tables, snapshots and disclosure history apart from its one position tick. -/
theorem ordinary_beacon_send_after (owner : Nat) (plaintext : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) (before : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) :
    ordinaryAfterH (.beaconSend owner plaintext) reply [] before client =
      ⟨RegistrationNativeLedger.record client.ledger
          ⟨.inl (.inr (.beaconSend owner (TranscriptAuthParts.absSlice plaintext))), reply⟩,
        client.roots, client.snapshots, RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history,
        client.flag⟩ := rfl

end GenericSend

attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Only the original actual Runtime fields used by record sends are identified; its SAME initial/Prepared objects and all other callbacks remain the original ones. -/
theorem control_runtime_record_fields
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit) :
    (controlRuntime initial prepared).setup =
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac ∧
      (controlRuntime initial prepared).reserveFrame =
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame ∧
      (controlRuntime initial prepared).wire = RegistrationNativeConcreteCodec.wire := ⟨rfl, rfl, rfl⟩

/-- The SAME actual control Runtime public Server send has joint successful client/H support with its actual successor, receive fields and stored publication; all support cuts are discharged internally. -/
theorem control_client_server_send_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (keyId : U64) (plaintext : Slice U8)
    (client : StateG CellService.Handle RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit Unit)
    (server : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server KernelH)
    (peer : RawCtxGenericRoleStorage.Peer KernelH (Array U8 151#usize))
    (serverFound : before.1.1.server.world.world.server = some server)
    (peerFound : server.records.server.peers keyId = some peer)
    (nonempty : (TranscriptAuthParts.absSlice plaintext).isEmpty = false)
    (small : (TranscriptAuthParts.absSlice plaintext).length ≤ 20)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : peer.kernel.send_chain = (direction, .lineage index))
    (available : peer.kernel.control.send_sequence ≠ core.num.U64.MAX) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ actual : Option RawCtxSourceSend.Encrypted × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit Unit,
      (actual.1, (ordinaryAfterH (.serverSend keyId plaintext) actual.1 [] before client, actual.2)) ∈
        support (simulateQ cells
          ((ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.serverSend keyId plaintext))).run (client, before))) ∧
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
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source world stop + CellService.coins
  obtain ⟨actual, member, fields⟩ := control_h_server_send_supported
    (RegistrationNativeWire.ledgerCodec cfg.wire) world stop cfg.route
    (TranscriptAuthParts.absSlice plaintext) keyId
    ((maskNativeH before.1.1, before.1.2), before.2) server peer serverFound peerFound nonempty small direction index chain available
  have joint := ordinary_server_send_h_supported cfg cells rootIndex target serverKid bounds refused
    keyId plaintext client before actual member
  exact ⟨actual, joint, fields⟩

/-- The SAME actual control Runtime public Beacon send has joint successful client/H support with its actual successor, receive fields and stored publication; all support cuts are discharged internally. -/
theorem control_client_beacon_send_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (owner : Nat) (plaintext : Slice U8)
    (client : StateG CellService.Handle RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit Unit)
    (selected : RegistrationNativeBeaconFrontend.Owner RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (found : before.1.1.beacons[owner]? = some selected)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (physical : before.1.1.server.world.world.owners[selected.worldOwner]? = some (.established shell kernel))
    (nonempty : (TranscriptAuthParts.absSlice plaintext).isEmpty = false)
    (small : (TranscriptAuthParts.absSlice plaintext).length ≤ 20)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (index : Nat)
    (chain : kernel.send_chain = (direction, .lineage index))
    (available : kernel.control.send_sequence ≠ core.num.U64.MAX) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ actual : Option RawCtxSourceSend.Encrypted × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit Unit,
      (actual.1, (ordinaryAfterH (.beaconSend owner plaintext) actual.1 [] before client, actual.2)) ∈
        support (simulateQ cells
          ((ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.beaconSend owner plaintext))).run (client, before))) ∧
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
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source world stop + CellService.coins
  obtain ⟨actual, member, fields⟩ := control_h_beacon_send_supported
    (RegistrationNativeWire.ledgerCodec cfg.wire) world stop cfg.route
    (TranscriptAuthParts.absSlice plaintext) owner
    ((maskNativeH before.1.1, before.1.2), before.2) selected found shell kernel physical nonempty small direction index chain available
  have joint := ordinary_beacon_send_h_supported cfg cells rootIndex target serverKid bounds refused
    owner plaintext client before actual member
  exact ⟨actual, joint, fields⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_server_send_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_server_send_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_beacon_send_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_beacon_send_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_server_send_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_server_send_h_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_beacon_send_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_beacon_send_h_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_server_send_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_server_send_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_beacon_send_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_beacon_send_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_record_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_runtime_record_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_client_server_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_client_server_send_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_client_beacon_send_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_client_beacon_send_supported

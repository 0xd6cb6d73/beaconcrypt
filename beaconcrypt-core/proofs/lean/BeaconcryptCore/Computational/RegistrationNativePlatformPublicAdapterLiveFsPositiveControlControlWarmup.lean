-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlControlClientSend
/-! Original selected-sender warmup retains the same installed private owner, client history and actual counter/lineage position before its single Test. -/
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
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- The actual public selected sender has its original stored kernel at the indicated counter and lineage, with the physical Beacon route retained. -/
def SenderAt : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat → StateH n source Unit Unit → Prop
  | .serverToBeacon, depth, before =>
      ∃ (server : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server KernelH)
        (peer : RawCtxGenericRoleStorage.Peer KernelH (Array U8 151#usize)),
        serverStoreH before = some server ∧ server.records.server.peers 1#u64 = some peer ∧
        peer.kernel.control.send_sequence.val = depth ∧
        peer.kernel.send_chain = (.serverToBeacon, .lineage depth)
  | .beaconToServer, depth, before =>
      ∃ (owner : RegistrationNativeBeaconFrontend.Owner source)
        (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH),
        before.1.1.beacons[0]? = some owner ∧
        before.1.1.server.world.world.owners[owner.worldOwner]? = some (.established shell kernel) ∧
        kernel.control.send_sequence.val = depth ∧ kernel.send_chain = (.beaconToServer, .lineage depth)

/-- A typed wrapper names exactly one original public selected-sender callback, preserving its complete client/H carrier. -/
noncomputable def senderClientH {E I : Type} {base : OracleSpec I}
    (cfg : Runtime n source Unit Unit E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8) :
    StateT (StateG CellService.Handle source Unit × StateH n source Unit Unit) (OracleComp CellSpec)
      (Option RawCtxSourceSend.Encrypted) :=
  match direction with
  | .serverToBeacon => ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.serverSend 1#u64 plaintext))
  | .beaconToServer => ordinaryClientH cfg rootIndex target serverKid bounds refused (.inr (.beaconSend 0 plaintext))

/-- The selected sender retains the SAME actual original low/ledger bookkeeping. -/
noncomputable def senderAfterH
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) (before : StateH n source Unit Unit)
    (client : StateG CellService.Handle source Unit) : StateG CellService.Handle source Unit :=
  match direction with
  | .serverToBeacon => ordinaryAfterH (.serverSend 1#u64 plaintext) reply [] before client
  | .beaconToServer => ordinaryAfterH (.beaconSend 0 plaintext) reply [] before client

private theorem small_counter_nonmax (sequence : U64) (small : sequence.val ≤ 2) :
    sequence ≠ core.num.U64.MAX := by
  intro equality
  have large : (core.num.U64.MAX).val > 2 := by decide
  rw [equality] at small
  omega

/-- One actual original selected-sender command has joint full client/H support and reaches its next counter/lineage, retaining private owners and all Test-relevant frontend/root/counter fields. -/
theorem control_client_send_step
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (depth : Nat) (bounded : depth ≤ 2) (plaintext : Slice U8)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (started : SenderAt direction depth before)
    (nonempty : (TranscriptAuthParts.absSlice plaintext).isEmpty = false)
    (small : (TranscriptAuthParts.absSlice plaintext).length ≤ 20) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ actual : Option RawCtxSourceSend.Encrypted × StateH n source Unit Unit,
      (actual.1, (senderAfterH direction plaintext actual.1 before client, actual.2)) ∈
        support (simulateQ cells
          ((senderClientH cfg rootIndex target serverKid bounds refused direction plaintext).run
            (client, before))) ∧
      actual.1 ≠ none ∧ SenderAt direction (depth + 1) actual.2 ∧
      actual.2.1.1.beacons = before.1.1.beacons ∧ frontendImage actual.2 = frontendImage before ∧
      actual.2.1.1.roots = before.1.1.roots ∧ actual.2.1.1.parsedAccepts = before.1.1.parsedAccepts ∧
      actual.2.1.2 = before.1.2 ∧ actual.2.2 = before.2 := by
  dsimp only
  cases direction with
  | serverToBeacon =>
    rcases started with ⟨server, peer, serverFound, peerFound, counter, chain⟩
    obtain ⟨actual, member, kernel, encrypted, reply, stored, owners, raw, beacons, provider, cache,
      front, roots, parsed, next, receive, receiveCache, receiveChain, slots, successor, keyId, sequence⟩ :=
      control_client_server_send_supported initial prepared world stop rootIndex target serverKid bounds refused
        1#u64 plaintext client before server peer serverFound peerFound nonempty small
        .serverToBeacon depth chain (small_counter_nonmax _ (by omega))
    refine ⟨actual, member, ?_, ?_, beacons, front, roots, parsed, provider, cache⟩
    · simp only [reply, ne_eq, reduceCtorEq, not_false_eq_true]
    · refine ⟨{server with records :=
          ⟨RawCtxGenericServer.putPeer server.records.server 1#u64 peer kernel, server.records.rawAttempts⟩},
        {peer with kernel := kernel}, stored, ?_, ?_, successor⟩
      · simp [RawCtxGenericServer.putPeer]
      · change kernel.control.send_sequence.val = depth + 1
        omega
  | beaconToServer =>
    rcases started with ⟨owner, shell, kernel, found, physical, counter, chain⟩
    obtain ⟨actual, member, nextKernel, encrypted, reply, stored, installed, server, raw, beacons, provider, cache,
      front, roots, parsed, next, receive, receiveCache, receiveChain, slots, successor, keyId, sequence⟩ :=
      control_client_beacon_send_supported initial prepared world stop rootIndex target serverKid bounds refused
        0 plaintext client before owner found shell kernel physical nonempty small
        .beaconToServer depth chain (small_counter_nonmax _ (by omega))
    refine ⟨actual, member, ?_, ?_, beacons, front, roots, parsed, provider, cache⟩
    · simp only [reply, ne_eq, reduceCtorEq, not_false_eq_true]
    · refine ⟨owner, shell, nextKernel, ?_, installed, ?_, successor⟩
      · rw [beacons]
        exact found
      · omega

/-- Original selected-sender bookkeeping preserves the complete Test/freshness metadata apart from the single disclosure-position tick. -/
theorem sender_after_fields
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8)
    (reply : Option RawCtxSourceSend.Encrypted) (before : StateH n source Unit Unit)
    (client : StateG CellService.Handle source Unit) :
    let after := senderAfterH direction plaintext reply before client
    after.roots = client.roots ∧ after.snapshots = client.snapshots ∧
      after.history.position = client.history.position + 1 ∧
      after.history.observations = client.history.observations ∧ after.flag = client.flag ∧
      after.ledger.ledger.test = client.ledger.ledger.test ∧ after.ledger.ledger.fresh = client.ledger.ledger.fresh := by
  cases direction <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- This is the original ordinary selected-sender loop, with its unchanged source callback order. -/
noncomputable def senderLoop (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (plaintext : Slice U8) (count : Nat) :
    OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
      (Option RawCtxSourceSend.Encrypted) :=
  match direction with
  | .serverToBeacon => RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop 1#u64 plaintext count
  | .beaconToServer => RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop 0 plaintext count

private theorem server_loop_succ {S : Type}
    (handler : QueryImpl (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
      (StateT S (OracleComp CellSpec))) (keyId : U64) (plaintext : Slice U8) (count : Nat) (before : S) :
    ((simulateQ handler (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop
      keyId plaintext (count + 1))).run before) =
      (((simulateQ handler (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop
        keyId plaintext count)).run before) >>= fun actual => (handler (.inr (.serverSend keyId plaintext))).run actual.2) := by
  change ((simulateQ handler
    ((RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop keyId plaintext count) >>= fun _ =>
      ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query
        (.inr (.serverSend keyId plaintext)) :
          OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
            (Option RawCtxSourceSend.Encrypted)))).run before) = _
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_spec_query]

private theorem beacon_loop_succ {S : Type}
    (handler : QueryImpl (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
      (StateT S (OracleComp CellSpec))) (owner : Nat) (plaintext : Slice U8) (count : Nat) (before : S) :
    ((simulateQ handler (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop
      owner plaintext (count + 1))).run before) =
      (((simulateQ handler (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop
        owner plaintext count)).run before) >>= fun actual => (handler (.inr (.beaconSend owner plaintext))).run actual.2) := by
  change ((simulateQ handler
    ((RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop owner plaintext count) >>= fun _ =>
      ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query
        (.inr (.beaconSend owner plaintext)) :
          OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
            (Option RawCtxSourceSend.Encrypted)))).run before) = _
  rw [simulateQ_bind, StateT.run_bind]
  simp only [simulateQ_spec_query]

/-- Each original loop successor runs its predecessor then ONE original send at the SAME complete reached client/H state. -/
theorem sender_loop_succ_run {E I : Type} {base : OracleSpec I}
    (cfg : Runtime n source Unit Unit E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (plaintext : Slice U8) (count : Nat)
    (before : StateG CellService.Handle source Unit × StateH n source Unit Unit) :
    ((simulateQ (ordinaryClientH cfg rootIndex target serverKid bounds refused)
      (senderLoop direction plaintext (count + 1))).run before) =
      (((simulateQ (ordinaryClientH cfg rootIndex target serverKid bounds refused)
        (senderLoop direction plaintext count)).run before) >>= fun actual =>
          (senderClientH cfg rootIndex target serverKid bounds refused direction plaintext).run actual.2) := by
  cases direction with
  | serverToBeacon => exact server_loop_succ _ _ _ _ _
  | beaconToServer => exact beacon_loop_succ _ _ _ _ _

/-- The SAME installed Server and routed physical Beacon kernels supply the original sender offset without a new kernel or route promise. -/
theorem registered_sender_at
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (before : StateH n source Unit Unit)
    (server : ServerInitialKernelAt 1#u64 before)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (found : before.1.1.beacons[0]? = some owner)
    (physical : before.1.1.server.world.world.owners[owner.worldOwner]? = some (.established shell
      (PqxdhServerAuthBeaconFirstOpening.published
        (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1)))) :
    SenderAt direction (match direction with | .serverToBeacon => 1 | .beaconToServer => 0) before := by
  cases direction with
  | serverToBeacon =>
    obtain ⟨server, peer, serverFound, peerFound, counter, receive, chain, receiveChain⟩ := server
    exact ⟨server, peer, serverFound, peerFound, congrArg (fun value => value.val) counter, chain⟩
  | beaconToServer => exact ⟨owner, shell, _, found, physical, rfl, rfl⟩

/-- The original short ordinary loop has joint supported execution at each SAME reached state, with the exact counter/lineage and full pre-Test client/owner metadata preserved. -/
theorem control_sender_loop_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (depth count : Nat) (bounded : depth + count ≤ 2) (plaintext : Slice U8)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (started : SenderAt direction depth before)
    (nonempty : (TranscriptAuthParts.absSlice plaintext).isEmpty = false)
    (small : (TranscriptAuthParts.absSlice plaintext).length ≤ 20) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ actual ∈ support (simulateQ cells
        ((simulateQ (ordinaryClientH cfg rootIndex target serverKid bounds refused)
          (senderLoop direction plaintext count)).run (client, before))),
      SenderAt direction (depth + count) actual.2.2 ∧
      actual.2.2.1.1.beacons = before.1.1.beacons ∧ frontendImage actual.2.2 = frontendImage before ∧
      actual.2.2.1.1.roots = before.1.1.roots ∧ actual.2.2.1.1.parsedAccepts = before.1.1.parsedAccepts ∧
      actual.2.2.1.2 = before.1.2 ∧ actual.2.2.2 = before.2 ∧
      actual.2.1.roots = client.roots ∧ actual.2.1.snapshots = client.snapshots ∧
      actual.2.1.history.position = client.history.position + count ∧
      actual.2.1.history.observations = client.history.observations ∧ actual.2.1.flag = client.flag ∧
      actual.2.1.ledger.ledger.test = client.ledger.ledger.test ∧
      actual.2.1.ledger.ledger.fresh = client.ledger.ledger.fresh ∧ (0 < count → actual.1 ≠ none) := by
  dsimp only
  revert bounded
  induction count with
  | zero =>
    intro bounded
    refine ⟨(none, (client, before)), ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · cases direction <;> simp only [senderLoop,
        RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop,
        RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff]
    · exact started
    · omega
  | succ count ih =>
    intro bounded
    obtain ⟨prior, member, atDepth, oldBeacons, oldFront, oldRoots, oldParsed, oldProvider, oldCache,
      clientRoots, snapshots, position, observations, flag, test, fresh, priorReply⟩ := ih (by omega)
    obtain ⟨sent, sentMember, nonnull, atNext, beacons, front, roots, parsed, provider, cache⟩ :=
      control_client_send_step initial prepared world stop rootIndex target serverKid bounds refused
        direction (depth + count) (by omega) plaintext prior.2.1 prior.2.2 atDepth nonempty small
    obtain ⟨newClientRoots, newSnapshots, newPosition, newObservations, newFlag, newTest, newFresh⟩ :=
      sender_after_fields direction plaintext sent.1 prior.2.2 prior.2.1
    refine ⟨(sent.1, (senderAfterH direction plaintext sent.1 prior.2.2 prior.2.1, sent.2)),
      ?_, ?_, beacons.trans oldBeacons, front.trans oldFront, roots.trans oldRoots,
      parsed.trans oldParsed, provider.trans oldProvider, cache.trans oldCache,
      newClientRoots.trans clientRoots, newSnapshots.trans snapshots, ?_,
      newObservations.trans observations, newFlag.trans flag, newTest.trans test, newFresh.trans fresh, ?_⟩
    · rw [sender_loop_succ_run, simulateQ_bind, mem_support_bind_iff]
      exact ⟨prior, member, sentMember⟩
    · simpa only [Nat.add_assoc] using atNext
    · change (senderAfterH direction plaintext sent.1 prior.2.2 prior.2.1).history.position =
        client.history.position + (count + 1)
      omega
    · intro positive
      exact nonnull

/-- Original warmup at position three reaches depth two from the SAME installed roles, derives its one-byte admission internally, and retains the actual full pre-Test client/H metadata. -/
theorem control_original_warmup_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (server : ServerInitialKernelAt 1#u64 before)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (found : before.1.1.beacons[0]? = some owner)
    (physical : before.1.1.server.world.world.owners[owner.worldOwner]? = some (.established shell
      (PqxdhServerAuthBeaconFirstOpening.published
        (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1)))) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ actual ∈ support (simulateQ cells
        ((simulateQ (ordinaryClientH cfg rootIndex target serverKid bounds refused)
          (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction 3#u64)).run (client, before))),
      SenderAt direction 2 actual.2.2 ∧
      actual.2.2.1.1.beacons = before.1.1.beacons ∧ frontendImage actual.2.2 = frontendImage before ∧
      actual.2.2.1.1.roots = before.1.1.roots ∧ actual.2.2.1.1.parsedAccepts = before.1.1.parsedAccepts ∧
      actual.2.2.1.2 = before.1.2 ∧ actual.2.2.2 = before.2 ∧
      actual.2.1.roots = client.roots ∧ actual.2.1.snapshots = client.snapshots ∧
      actual.2.1.history.position = client.history.position +
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmupCount direction 3#u64 ∧
      actual.2.1.history.observations = client.history.observations ∧ actual.2.1.flag = client.flag ∧
      actual.2.1.ledger.ledger.test = client.ledger.ledger.test ∧
      actual.2.1.ledger.ledger.fresh = client.ledger.ledger.fresh ∧ actual.1 ≠ none := by
  dsimp only
  let depth := match direction with | .serverToBeacon => 1 | .beaconToServer => 0
  let count := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmupCount direction 3#u64
  have total : depth + count = 2 := by cases direction <;> rfl
  have positive : 0 < count := by cases direction <;> decide
  have started : SenderAt direction depth before := by
    have actual := registered_sender_at direction before server owner shell found physical
    cases direction <;> exact actual
  obtain ⟨actual, member, atDepth, beacons, front, roots, parsed, provider, cache,
    clientRoots, snapshots, position, observations, flag, test, fresh, nonnull⟩ :=
    control_sender_loop_supported initial prepared world stop rootIndex target serverKid bounds refused
      direction depth count (by omega) RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload
      client before started (by decide) (by decide)
  refine ⟨actual, ?_, ?_, beacons, front, roots, parsed, provider, cache, clientRoots,
    snapshots, position, observations, flag, test, fresh, nonnull positive⟩
  · cases direction <;> exact member
  · rw [← total]
    exact atDepth

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SenderAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SenderAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.senderClientH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.senderClientH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.senderAfterH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.senderAfterH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_client_send_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_client_send_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_after_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_after_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.senderLoop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.senderLoop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_loop_succ_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_loop_succ_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_sender_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_sender_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_sender_loop_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_sender_loop_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_original_warmup_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_original_warmup_supported

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey
/-! The post-Test session of the retained-key continuation (S8b). On every supported outcome of the fixture run at the tested position with no inserted reads, for every shared KEM tag and HMAC, the run's own registration, Finish, warm-up and Test cuts lift to the actual typed runtime: the Finish outcome is a supported outcome of the actual Finish, so the Finish-level facts hold (`Residual.opened_claim_full`); the warm-up advances the receive-ahead session to offset one; the Test's coin keeps it and the Test send advances it to offset two on the post-Test native state, leaving the receiver untouched. The tested sender's kernel at the single Test snapshot is the sender's kernel right before the Test send (the coin only changes primitive counters), so its sending chain is one functional KDF step along the receiver's receive chain on the post-Test state. With the witness facts of the fixture run, that chain is the chain of the tested send of the recorded birth. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (testPosition testedDepth receiver sender
  valid_testPosition)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (step)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession (Session session_base coin_session
  beacon_send_session server_send_session beacon_loop_session server_loop_session)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle warmup warmupCount test_message_shape)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
variable {n : Nat} {A : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P
private abbrev HighSpec := RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned


private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control

private theorem warmup_one (d : Direction) : warmupCount d (testPosition d) = 1 := by
  cases d <;> rfl

/-- Reinstalling a World with the same Server and the same Beacon phases keeps every record owner's native kernel. -/
theorem kernel_world (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (state : Native n)
    (world : PqxdhRecordLiftWorld.State n) (sameServer : world.server = state.server.world.world.1.server)
    (sameOwners : world.owners = state.server.world.world.1.owners) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (RegistrationNativePlatformOrdinaryExperiment.replaceWorld state world) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner state := by
  cases owner with
  | serverPeer identifier =>
      change (world.server.bind fun server => (server.records.server.peers identifier).map RawCtxServerRouting.Peer.kernel) = _
      rw [sameServer]
      rfl
  | beacon index =>
      change ((state.beacons[index]?).bind fun beacon =>
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel world.owners[beacon.worldOwner]?) = _
      rw [sameOwners]
      rfl

private theorem not_max (sequence : U64) (offset : Nat) (small : sequence.val = offset) (bound : offset ≤ 100) :
    sequence ≠ core.num.U64.MAX := by
  have maxValue : (core.num.U64.MAX : U64).val = 18446744073709551615 := rfl
  intro exhausted
  rw [exhausted, maxValue] at small
  omega

/-- The post-Test session of the fixture run. On every supported outcome of the fixture run at the tested position with no inserted reads, the run's single Test snapshot selects an origin and a sender kernel, the post-Test native state carries the receive-ahead session at offset two, and the receiver's kernel there has a receive chain one functional KDF step behind the sender's chain at the snapshot. -/
theorem session_post (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (middle : Option RawCtxSourceSend.Encrypted × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : middle ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac
      bounds d (testPosition d) [] packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential) (current receiving : ratchet.concrete.ConcreteRatchetKernel),
      middle.2.2.2 = [snapshot] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d)
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential snapshot) = some current ∧
      Session hmac d 2 middle.2.2.1.1.1.1.1.1.1 ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (receiver d) middle.2.2.1.1.1.1.1.1.1 = some receiving ∧
      current.refined.send_chain = (step (execute hmac))^[1] receiving.refined.receive_chain := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨otherReady, normal, started⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started
    sharedTag hmac packet (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.packet_sampled sharedTag hmac packet)
  have sameReady : otherReady = ready := Option.some.inj (normal.symm.trans returned)
  subst otherReady
  have atStart := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned
  obtain ⟨otherInitial, sameInitial, owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac (some ready.initial) started
  have same : otherInitial = ready.initial := (Option.some.inj sameInitial).symm
  subst otherInitial
  obtain ⟨finished, warmed, snapshot, _chosen, reached, listed, _handled, _drawn, ⟨counts, frame⟩, _readyAt, _rest⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_facts sharedTag hmac bounds d (testPosition d)
      [] (valid_testPosition d) packet ready returned middle supported
  obtain ⟨prefixCut, finishCall, encoded, fits, prefixSupport, prefixReply, _root, _kem, _build, finishSupport, success,
    finishState, _finishLedger, _calls, warmSupport, _warm, clean, testSupport, _tested⟩ := reached
  have prefixReached := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.build_prefix sharedTag hmac bounds
    ready.initial started _ atStart prefixCut prefixSupport
  obtain ⟨called, calledSupport, _values, calledState, _calledCalls⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported sharedTag hmac ready.initial.created
      ready.initial.credential bounds prefixCut.1.2 encoded fits prefixCut.2 finished finishSupport
  have sameRuntime := congrArg (fun key => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
    (n := n) sharedTag hmac ready.initial.created key
    (.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded)))) owned
  rw [sameRuntime] at calledSupport
  have actualFinish : some (ready.initial.created, ((prefixCut.1, prefixCut.2.1.1.1.1), prefixCut.2.1.1.1.2), called) ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishOutcomes (n := n) sharedTag hmac bounds) := by
    unfold RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishOutcomes
    simp only [mem_support_bind_iff]
    refine ⟨some (ready.initial.created, ((prefixCut.1, prefixCut.2.1.1.1.1), prefixCut.2.1.1.1.2)), prefixReached, ?_⟩
    simp only [prefixReply, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨called, calledSupport, rfl⟩
  have opened := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual.opened_claim_full (n := n) sharedTag hmac
    bounds _ _ _ actualFinish
  have sameAfter : called.1.2 = finishCall.1.2 := congrArg Prod.fst (calledState.symm.trans finishState)
  rw [sameAfter] at opened
  have base := session_base hmac d finishCall success opened
  have warmNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support sharedTag hmac
    ready.initial.created ready.initial.credential bounds finished.1.2 (warmup d (testPosition d)) finished.2 warmed warmSupport
  have stateNative := congrArg Prod.fst finishState
  have statePlatform := congrArg Prod.snd finishState
  rw [stateNative, statePlatform] at warmNative
  have warmTyped : (warmed.1.1, (warmed.2.1.1.1.1, warmed.2.1.1.1.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac ready.initial.created
        ready.initial.credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.core .P)
          (warmup d (testPosition d))))).run (finishCall.1.2, finishCall.2)) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_typed, support_map]
    exact ⟨_, warmNative, rfl⟩
  have testNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.native_support sharedTag hmac
    ready.initial.created ready.initial.credential bounds warmed.1.2 (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test d)
    warmed.2 _ testSupport
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.run_test sharedTag hmac ready.initial.created
    ready.initial.credential bounds warmed.1.2 clean.1 d] at testNative
  simp only [mem_support_bind_iff] at testNative
  obtain ⟨⟨⟨coin, coined⟩, platform⟩, drawn, following⟩ := testNative
  have shape := test_message_shape (decide (coin = 1))
  obtain ⟨coinCounts, coinFrame⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin.coin_frame sharedTag hmac
    ready.initial.created ready.initial.credential 1 coin _ _ _ _ drawn
  have senderAt : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d)
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d) coined := by
    rw [frame, coinFrame]
    exact (kernel_world _ _ _ rfl rfl).trans (kernel_world _ _ _ rfl rfl).symm
  cases d with
  | beaconToServer =>
      simp only [mem_support_bind_iff, mem_support_pure_iff] at following
      obtain ⟨emitted, sent, resultEq⟩ := following
      have post : middle.2.2.1.1.1.1.1.1.1 = emitted.1.2 := congrArg (fun outcome => outcome.1.2) resultEq
      simp only [warmup, RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.beacon_compile] at warmTyped
      have warmSession := beacon_loop_session sharedTag hmac ready.initial.created ready.initial.credential
        (TranscriptAuthParts.absSlice payload) (by decide) (by decide) 0 finishCall.1.2 base _
        (by rw [warmup_one]; omega) _ warmTyped
      rw [warmup_one] at warmSession
      have coinSession := coin_session sharedTag hmac ready.initial.created ready.initial.credential .beaconToServer _ 1 coin
        warmed.2.1.1.1.1 coined warmSession warmed.2.1.1.1.2 platform drawn
      have postSession := beacon_send_session sharedTag hmac ready.initial.created ready.initial.credential _ shape.1 shape.2
        (0 + 1) (by omega) coined coinSession platform emitted sent
      obtain ⟨server, peer, owner, shell, kernel, serverAt, peerAt, ownerAt, kernelAt, _shellKey, _pinned, _associated,
        _valid, _empty, receive, chain, counter⟩ := coinSession
      have available := not_max kernel.refined.control.send_sequence 1 (by rw [counter, receive]) (by omega)
      obtain ⟨_message, _current, _returned, _installed, _key, _progress, _beacons, _pool, serverKept⟩ :=
        RegistrationNativePlatformPublicAdapterRecordReachabilitySend.beacon_native_step sharedTag hmac ready.initial.created
          ready.initial.credential _ shape.1 shape.2 0 coined owner ownerAt shell kernel kernelAt available platform emitted sent
      refine ⟨snapshot, kernel, peer.kernel, listed, ?_, by rw [post]; exact postSession, ?_, chain⟩
      · rw [senderAt]
        simp only [sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, ownerAt, Option.bind_some,
          kernelAt, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel]
      · rw [post]
        simp only [receiver, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, serverKept, serverAt,
          Option.bind_some, peerAt, Option.map_some]
  | serverToBeacon =>
      simp only [mem_support_bind_iff, mem_support_pure_iff] at following
      obtain ⟨emitted, sent, resultEq⟩ := following
      have post : middle.2.2.1.1.1.1.1.1.1 = emitted.1.2 := congrArg (fun outcome => outcome.1.2) resultEq
      simp only [warmup, RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.server_compile] at warmTyped
      have warmSession := server_loop_session sharedTag hmac ready.initial.created ready.initial.credential
        (TranscriptAuthParts.absSlice payload) (by decide) (by decide) 0 finishCall.1.2 base _
        (by rw [warmup_one]; omega) _ warmTyped
      rw [warmup_one] at warmSession
      have coinSession := coin_session sharedTag hmac ready.initial.created ready.initial.credential .serverToBeacon _ 1 coin
        warmed.2.1.1.1.1 coined warmSession warmed.2.1.1.1.2 platform drawn
      have postSession := server_send_session sharedTag hmac ready.initial.created ready.initial.credential _ shape.1 shape.2
        (0 + 1) (by omega) coined coinSession platform emitted sent
      obtain ⟨server, peer, owner, shell, kernel, serverAt, peerAt, ownerAt, kernelAt, _shellKey, _pinned, _associated,
        _valid, _empty, receive, chain, counter⟩ := coinSession
      have available := not_max peer.kernel.refined.control.send_sequence 2 (by rw [counter, receive]) (by omega)
      obtain ⟨_message, _currentServer, _currentPeer, _returned, _installed, _found, _key, _progress, _identity, _metadata,
        beacons, _pool, owners⟩ :=
        RegistrationNativePlatformPublicAdapterRecordReachabilitySend.server_native_step sharedTag hmac ready.initial.created
          ready.initial.credential _ shape.1 shape.2 1#u64 coined server serverAt peer peerAt available platform emitted sent
      refine ⟨snapshot, peer.kernel, kernel, listed, ?_, by rw [post]; exact postSession, ?_, chain⟩
      · rw [senderAt]
        simp only [sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, serverAt, Option.bind_some,
          peerAt, Option.map_some]
      · rw [post]
        simp only [receiver, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, beacons, ownerAt,
          Option.bind_some, owners, kernelAt, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel]

private theorem argument_small (value : Nat) : CborSizing.argumentLen value ≤ 9 := by
  unfold CborSizing.argumentLen
  split_ifs <;> omega

private theorem small_fits (bytes : Pqxdh.Bytes) (small : bytes.length ≤ 200) : bytes.length ≤ Usize.max := by
  have bound : (200 : Nat) ≤ Usize.max := by
    cases System.Platform.numBits_eq with
    | inl bits => simp [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
    | inr bits => simp [Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  omega

/-- A sealed zero-tag control frame of a short plaintext fits a public slice. -/
theorem frame_fits (args : RawCtxSourceSend.SealInput) (plaintext : Pqxdh.Bytes) (small : plaintext.length ≤ 20)
    (digest : CtxRomAuth.CtxDigest) :
    (CborTransport.render (RawCtxSourceSeal.frame args plaintext (List.replicate 16 0) digest.toList)).length ≤ Usize.max := by
  apply small_fits
  have payloadLength : (RawCtxSourceSeal.frame args plaintext (List.replicate 16 0) digest.toList).payload.length =
      plaintext.length + 16 + 64 := by
    simp [RawCtxSourceSeal.frame]
  rw [CborTransport.render_length _ (by omega)]
  unfold CborSizing.frameLen CborSizing.byteStringLen
  have first := argument_small (RawCtxSourceSeal.frame args plaintext (List.replicate 16 0) digest.toList).sequence.val
  have second := argument_small (RawCtxSourceSeal.frame args plaintext (List.replicate 16 0) digest.toList).sender.val
  have third := argument_small (RawCtxSourceSeal.frame args plaintext (List.replicate 16 0) digest.toList).payload.length
  omega

/-- The ciphertext returned by an actual typed Beacon send of an established owner fits a public slice. -/
theorem beacon_send_fits (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (index : Nat) (before : Native n)
    (selectedOwner : RegistrationNativeBeaconFrontend.Owner control) (foundOwner : before.beacons[index]? = some selectedOwner)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (selected : before.server.world.world.1.owners[selectedOwner.worldOwner]? = some (.established shell kernel))
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (sent : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (sending : sent ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac
      created owned (.inr (.beaconSend index plaintext))).run before).run previous)) :
    ∀ message, sent.1.1 = some message → message.ciphertext.length ≤ Usize.max := by
  intro message returned
  obtain ⟨actual, called, sentEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_send_lower sharedTag hmac created
      owned index plaintext small before selectedOwner foundOwner shell kernel selected previous sent sending
  obtain ⟨sealedMessage, sealedReturned, receipt, _server⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.beacon_send_cached sharedTag hmac _
      plaintext nonempty small selectedOwner.worldOwner before.server.world.world.1 shell kernel selected available previous actual called
  subst sentEq
  have sameMessage : sealedMessage = message := Option.some.inj (sealedReturned.symm.trans returned)
  subst sameMessage
  obtain ⟨args, digest, _sealed, shapeEq, _cached⟩ := receipt
  rw [shapeEq]
  exact frame_fits args plaintext small digest

/-- The ciphertext returned by an actual typed Server send of a stored peer fits a public slice. -/
theorem server_send_fits (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (kid : U64) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (before : Native n)
    (server : PqxdhRecordLiftWorld.Server) (selected : before.server.world.world.1.server = some server)
    (peer : RawCtxServerRouting.Peer (Std.Array U8 151#usize)) (found : server.records.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (sent : (Option RawCtxSourceSend.Encrypted × Native n) × Unit)
    (sending : sent ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac
      created owned (.inr (.serverSend kid plaintext))).run before).run previous)) :
    ∀ message, sent.1.1 = some message → message.ciphertext.length ≤ Usize.max := by
  intro message returned
  obtain ⟨actual, called, sentEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_send_lower sharedTag hmac created
      owned kid plaintext small before server selected peer found previous sent sending
  obtain ⟨sealedMessage, sealedReturned, receipt, _owners⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadSendWorld.server_send_cached sharedTag hmac _
      _ plaintext nonempty small kid before.server.world.world.1 server selected peer found available previous actual called
  subst sentEq
  have sameMessage : sealedMessage = message := Option.some.inj (sealedReturned.symm.trans returned)
  subst sameMessage
  obtain ⟨args, digest, _sealed, shapeEq, _cached⟩ := receipt
  rw [shapeEq]
  exact frame_fits args plaintext small digest

/-- The retained target slot on the continuation run. Every supported outcome of the retained-key run extends a supported fixture-run outcome whose single Test snapshot selects the tested sender's kernel `current`; the continuation keeps that snapshot list and the ledger's Test state, only appends to the public transcript, and its final live read of the receiver's skipped-key slot at the tested position returns the retained material, which is the material of one functional KDF step on the sender's chain at the snapshot. -/
theorem retained_slot (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Option Bool × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedRun
      sharedTag hmac bounds d packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ middle, middle ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
        d (testPosition d) [] packet ready returned) ∧
      ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
          ready.initial.created ready.initial.credential) (current : ratchet.concrete.ConcreteRatchetKernel) (earlier : History),
        middle.2.2.2 = [snapshot] ∧
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d)
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential snapshot) = some current ∧
        result.2.2.2 = middle.2.2.2 ∧
        result.2.1.ledger.test = middle.2.1.ledger.test ∧
        (∃ tail, result.2.1.ledger.transcript = middle.2.1.ledger.transcript ++ tail) ∧
        RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2 =
          RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.skipped (receiver d) (testPosition d))
            (some (.material (ratchet.concrete.interpretedStep (execute hmac) current.refined.send_chain).material)) earlier := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨middle, middleSupport, continued⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retained_split sharedTag hmac bounds d packet ready
      returned result supported
  obtain ⟨phase, kept, erased, sameLedger, sameSnapshots, history⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.continuation_steps sharedTag hmac
      ready.initial.created ready.initial.credential bounds d middle.2 result continued
  have ordinaryNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support sharedTag hmac
    ready.initial.created ready.initial.credential bounds middle.2.1
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinaryPart d) middle.2.2.1.1.1 _ erased
  obtain ⟨⟨tail, appended⟩, _roster⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary.ordinary_frame sharedTag hmac
      ready.initial.created ready.initial.credential bounds middle.2.1
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinaryPart d) _ _ _ ordinaryNative
  have testKept := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinary_test sharedTag hmac
    ready.initial.created ready.initial.credential bounds middle.2.1
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinaryPart d) _ _ _ ordinaryNative
  obtain ⟨snapshot, current, receiving, listed, senderAt, postSession, receiverAt, chainKey⟩ :=
    session_post sharedTag hmac bounds d packet ready returned middle middleSupport
  have slotRead : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential
      (.skipped (receiver d) (testPosition d)) phase.2.2.1.1.1.1.1.1.1 =
      some (.material (ratchet.concrete.interpretedStep (execute hmac) current.refined.send_chain).material) := by
    cases d with
    | beaconToServer =>
        obtain ⟨sent, sending, rest⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.beacon_part sharedTag
          hmac ready.initial.created ready.initial.credential bounds middle.2.1 _ _ _ ordinaryNative
        obtain ⟨server, peer, owner, shell, kernel, serverAt, peerAt, ownerAt, kernelAt, shellKey, _pinned, associated,
          valid, empty, receive, chain, counter⟩ := postSession
        have available := not_max kernel.refined.control.send_sequence 2 (by rw [counter, receive]) (by omega)
        obtain ⟨message, sentReturned, sequenceEq, accepts⟩ :=
          RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.beacon_to_server sharedTag hmac
            ready.initial.created ready.initial.credential (TranscriptAuthParts.absSlice payload) (by decide) (by decide) _ server
            serverAt 1#u64 peer peerAt 0 owner ownerAt shell kernel kernelAt shellKey associated valid empty 2 chain counter
            (by decide) available _ sent sending
        have fits := beacon_send_fits sharedTag hmac ready.initial.created ready.initial.credential
          (TranscriptAuthParts.absSlice payload) (by decide) (by decide) 0 _ owner ownerAt shell kernel kernelAt available _ sent
          sending message sentReturned
        obtain ⟨received, receivedSupport, finalNative⟩ := rest message sentReturned fits
        obtain ⟨_decrypted, currentServer, currentPeer, storedServer, storedPeer, _identity, _metadata, skipped, _owners,
          _beacons⟩ := accepts received receivedSupport
        have slot := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.previous_slot hmac peer.kernel
          currentPeer.kernel 2 message.sequence (by decide) sequenceEq skipped (testPosition .beaconToServer)
          (by rw [receive]; rfl)
        have here : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (receiver .beaconToServer)
            middle.2.2.1.1.1.1.1.1.1 = some peer.kernel := by
          simp only [receiver, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, serverAt,
            Option.bind_some, peerAt, Option.map_some]
        have sameReceiving : receiving = peer.kernel := Option.some.inj (receiverAt.symm.trans here)
        subst sameReceiving
        have retained : RawCtxProtocolReveals.skippedKey currentPeer.kernel (testPosition .beaconToServer) =
            .Some (ratchet.concrete.interpretedStep (execute hmac) current.refined.send_chain).material := by
          rw [slot, chainKey]
        have finalEq : phase.2.2.1.1.1.1.1.1.1 = received.1.2 := finalNative
        rw [finalEq]
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, receiver,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, storedServer, Option.bind_some, storedPeer,
          Option.map_some, retained]
    | serverToBeacon =>
        obtain ⟨sent, sending, rest⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.server_part sharedTag
          hmac ready.initial.created ready.initial.credential bounds middle.2.1 _ _ _ ordinaryNative
        obtain ⟨server, peer, owner, shell, kernel, serverAt, peerAt, ownerAt, kernelAt, _shellKey, pinned, associated,
          valid, empty, receive, chain, counter⟩ := postSession
        have available := not_max peer.kernel.refined.control.send_sequence 3 (by rw [counter, receive]) (by omega)
        obtain ⟨message, sentReturned, sequenceEq, accepts⟩ :=
          RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadNative.server_to_beacon sharedTag hmac
            ready.initial.created ready.initial.credential (TranscriptAuthParts.absSlice payload) (by decide) (by decide) _ server
            serverAt 1#u64 peer peerAt 0 owner ownerAt shell kernel kernelAt pinned associated.symm valid empty 2 chain counter
            (by decide) available _ sent sending
        have fits := server_send_fits sharedTag hmac ready.initial.created ready.initial.credential 1#u64
          (TranscriptAuthParts.absSlice payload) (by decide) (by decide) _ server serverAt peer peerAt available _ sent sending
          message sentReturned
        obtain ⟨received, receivedSupport, finalNative⟩ := rest message sentReturned fits
        obtain ⟨_decrypted, stepped, storedOwner, skipped, _serverKept, beacons⟩ := accepts received receivedSupport
        have slot := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadStep.previous_slot hmac kernel
          stepped 2 message.sequence (by decide) sequenceEq skipped (testPosition .serverToBeacon) (by rw [receive]; rfl)
        have here : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (receiver .serverToBeacon)
            middle.2.2.1.1.1.1.1.1.1 = some kernel := by
          simp only [receiver, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, ownerAt,
            Option.bind_some, kernelAt, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel]
        have sameReceiving : receiving = kernel := Option.some.inj (receiverAt.symm.trans here)
        subst sameReceiving
        have retained : RawCtxProtocolReveals.skippedKey stepped (testPosition .serverToBeacon) =
            .Some (ratchet.concrete.interpretedStep (execute hmac) current.refined.send_chain).material := by
          rw [slot, chainKey]
        have finalEq : phase.2.2.1.1.1.1.1.1.1 = received.1.2 := finalNative
        rw [finalEq]
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, receiver,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, beacons, ownerAt, Option.bind_some,
          storedOwner, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, retained]
  refine ⟨middle, middleSupport, snapshot, current,
    RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential phase.2.2, listed, senderAt, sameSnapshots.trans kept, ?_, ⟨tail, ?_⟩, ?_⟩
  · rw [sameLedger]
    exact testKept
  · rw [sameLedger]
    exact appended
  · rw [history, slotRead]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.kernel_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.kernel_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.session_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.session_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.frame_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.frame_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.beacon_send_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.beacon_send_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.server_send_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.server_send_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.retained_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.retained_slot

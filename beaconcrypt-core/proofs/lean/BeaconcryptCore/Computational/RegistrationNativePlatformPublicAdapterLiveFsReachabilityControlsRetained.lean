-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls
/-! Retained-target-key negative controls of the live forward-secrecy theorem (S8b, decision #1039). On the honest fixture run, extended after the unchanged Test at the tested position by one more send of the tested sender, the opposite role's actual public raw receive of exactly the returned ciphertext, and a live read of the receiver's skipped-key slot at the tested position (Beacon to Server: Test at sequence 2, read `(.skipped (.serverPeer 1) 2)`; Server to Beacon: Test at sequence 3, read `(.skipped (.beacon 0) 3)`), every supported outcome, for every shared KEM tag and every HMAC, has the live witness with the same target as the fixture run (so the control is not vacuous), its last read-history observation is that skipped read returning retained key material, the key bytes of that material are blocked by the witness (they are the tested message key), and the target is therefore not fresh. Consequently the literal final-endpoint record game on this continuation adversary outputs `true` with probability zero, in both directions. The control shows that a key retained in the receiver's skipped-key cache after an out-of-order delivery is a genuine disclosure path that the freshness condition excludes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac fixtureBudget testPosition
  testedDepth target receiver sender valid_testPosition)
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



/-- Retained-key negative control, run level (both directions, every shared KEM tag and every HMAC). On every supported outcome of the retained-key continuation run, the live witness with the final game's arguments exists and names the fixture target, the last read-history observation is the receiver's skipped-key read at the tested position returning retained material `v`, the key bytes of `v` are blocked by the witness, and the witness is not fresh. -/
theorem retained_key_ineligible (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Option Bool × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedRun
      sharedTag hmac bounds d packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (w : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness fixtureBudget) (v : ratchet.RatchetMaterial),
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) = some w ∧
        w.target = target d ∧
        (∃ position, (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2).observations.getLast? =
          some (position, .skipped (receiver d) (testPosition d), some (.material v))) ∧
        (⟨v.key.bytes⟩ : ratchet.RatchetChain) ∈ w.blocked ∧
        ¬ RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh w
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨middle, middleSupport, snapshot, current, earlier, listed, senderAt, sameSnapshots, sameTest, ⟨tail, appended⟩,
    history⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedSession.retained_slot sharedTag hmac bounds d
      packet ready returned result supported
  obtain ⟨witnessed, origin, chosenCurrent, witnessListed, handled, chosen, _associated, depth, chain, _witnessMiddle⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_eq sharedTag hmac bounds d [] packet ready
      returned middle middleSupport
  have sameSnapshot : witnessed = snapshot := List.singleton_inj.mp (witnessListed.symm.trans listed)
  subst sameSnapshot
  have live : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel (Tagged sharedTag hmac)
      ready.initial.created ready.initial.credential witnessed = some chosenCurrent := by
    unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected at chosen
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at chosen
    obtain ⟨found, foundAt, _origin, _originAt, _sameOrigin, sameFound⟩ := chosen
    rw [foundAt, sameFound]
  have senderOwner : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner (testHandle d) = sender d := by
    cases d <;> rfl
  have nativeLive := live
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.kernel_native, handled, senderOwner, senderAt] at nativeLive
  have sameCurrent : current = chosenCurrent := Option.some.inj nativeLive
  subst sameCurrent
  obtain ⟨finished, warmed, factsSnapshot, _coin, reached, factsListed, _factsHandled, _drawn, ⟨counts, frame⟩, _readyAt,
      _aligned, key, owner, shaped, ownerAt, _ownerKey, ownerHandle, pair, row, pairKey⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_facts sharedTag hmac bounds d (testPosition d)
      [] (valid_testPosition d) packet ready returned middle middleSupport
  have sameFacts : factsSnapshot = witnessed := List.singleton_inj.mp (factsListed.symm.trans listed)
  subst sameFacts
  have finalShape := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_append _ wire _ tail key
    shaped
  rw [← appended] at finalShape
  have session : RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential result.2.1.ledger.transcript factsSnapshot = some 0 := by
    cases d with
    | beaconToServer =>
      exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.owner_session sharedTag hmac
        ready.initial.created ready.initial.credential factsSnapshot _ key handled finalShape
    | serverToBeacon =>
      obtain ⟨prefixCut, _actual, encoded, fits, prefixSupport, _prefixReply, _root, _kem, _build, finishSupport, _success,
        _finishState, _finishLedger, _calls, warmSupport, _warm, _clean, _testSupport, _tested⟩ := reached
      have sameSessions : (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential factsSnapshot).server.sessions = warmed.2.1.1.1.1.server.sessions := by
        rw [frame]
        exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.replace_sessions _ _
      obtain ⟨_origin, _original, _selected, _entry, tested⟩ :=
        RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.peer_session_cut sharedTag hmac bounds
          .serverToBeacon (testPosition .serverToBeacon) [] packet ready returned middle middleSupport prefixCut finished warmed
          encoded fits prefixSupport finishSupport warmSupport factsSnapshot (by rw [listed]; exact List.mem_singleton_self _)
          1#u64 handled current live sameSessions
      exact tested _
  have keyHead : ((RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential factsSnapshot).pool.keys.map Prod.fst)[0]? = some key := by
    simp only [List.getElem?_map, row, Option.map_some, pairKey]
  have heldHead : ((RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential factsSnapshot).beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[0]? = some 0 := by
    simp only [List.getElem?_map, ownerAt, Option.map_some, ownerHandle]
  have first := (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.single_test sharedTag hmac bounds d []
    packet ready returned middle middleSupport).2
  have witnessed := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_of sharedTag hmac
    ready.initial.created ready.initial.credential d (result.1, result.2.1) result.2.2
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential result.2.2) factsSnapshot origin current key (by rw [sameSnapshots, listed]; rfl) handled chosen
    depth session finalShape keyHead heldHead (by rw [sameTest]; exact first)
  have blocked : (⟨(ratchet.concrete.interpretedStep (execute hmac) current.refined.send_chain).material.key.bytes⟩ :
      ratchet.RatchetChain) ∈
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.expected sharedTag hmac d origin.birth).blocked := by
    rw [chain]
    exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.tested_key_blocked sharedTag hmac
      origin.birth (testedDepth d)
  refine ⟨RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.expected sharedTag hmac d origin.birth,
    (ratchet.concrete.interpretedStep (execute hmac) current.refined.send_chain).material, witnessed, rfl,
    ⟨earlier.position, ?_⟩, blocked, ?_⟩
  · rw [history]
    simp [RegistrationNativePlatformPublicAdapterLiveDisclosure.note]
  · rw [history]
    exact (RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.byte_aliases_not_fresh _ earlier _).1 _ blocked

/-- Retained-key negative control, game level: the literal final-endpoint record game (eligibility mode, fixture primitives and budget, accept-all filter, constant guess) on the retained-key continuation adversary outputs `true` with probability zero, in both directions. -/
theorem retained_zero (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame (n := n) bounds d] {true} = 0 := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame
  apply RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_zero_of_all fixtureTag fixtureHmac bounds
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedAdversary d) fixtureBudget
    (fun _ => true) (fun _ => false) false
  intro packet ready returned result supported
  obtain ⟨w, _v, found, _target, _last, _blocked, stale⟩ :=
    retained_key_ineligible fixtureTag fixtureHmac bounds d packet ready returned result supported
  unfold RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision
  rw [RegistrationNativePlatformPublicAdapterLiveFsEvents.record_eq, found]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Bool.eq_false_iff]
  intro eligible
  obtain ⟨_, _, other, otherFound, _, fresh⟩ :=
    (RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff _ _ _ _ _ _).mp eligible
  rw [found] at otherFound
  cases otherFound
  exact stale fresh

/-- Retained-key negative control, Beacon to Server (Test at sequence 2, read of the Server peer 1 skipped slot 2): the game outputs `true` with probability zero. -/
theorem retained_zero_b2s (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame (n := n) bounds .beaconToServer]
      {true} = 0 :=
  retained_zero bounds .beaconToServer

/-- Retained-key negative control, Server to Beacon (Test at sequence 3, read of the Beacon 0 skipped slot 3): the game outputs `true` with probability zero. -/
theorem retained_zero_s2b (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame (n := n) bounds .serverToBeacon]
      {true} = 0 :=
  retained_zero bounds .serverToBeacon

/-- The schedule of the retained-key reads is the decision #1039 schedule: the Server peer 1 slot 2 for Beacon to Server and the Beacon 0 slot 3 for Server to Beacon. -/
theorem retained_reads :
    (receiver .beaconToServer, testPosition .beaconToServer) = (.serverPeer 1#u64, 2#u64) ∧
      (receiver .serverToBeacon, testPosition .serverToBeacon) = (.beacon 0, 3#u64) :=
  ⟨rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_key_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_key_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero_b2s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero_b2s

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero_s2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero_s2b

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_reads

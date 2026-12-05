-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped
/-! Run-trace facts of the instrumented fixture run for the live witness (S2 of the live forward-secrecy non-vacuity controls). On every supported outcome of the root/test-instrumented record reachability control run, for any indexed reads and every HMAC: (a) the final test snapshot list is exactly one snapshot, for the tested handle, taken right after the Test's coin from the warm-up cut of the same run; (b) at that snapshot the tested sender's kernel is ready for the Test record (S-FIX7 `Ready`), and the S-FIX7 client-cut receipts hold at the run's own cuts; (c) owner/KEM alignment holds along the unstopped instrumented handler, so at the snapshot Beacon owner 0 has KEM handle 0 and KEM pool row 0 holds its public key, which is the PQ key accepted in the registration transcript. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
variable {n : Nat} {A B : Type}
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

private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control
private abbrev Value := Option RawCtxSourceSend.Encrypted
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave (interleave_count count_bind count_query)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps (phase_erase phase_keep reads_keep query_erase
  embed_notTest)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest (test_step coin_native)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach (ReachedAt reached_at finish_some)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle)

/-- Exact test snapshot list of the instrumented fixture run (part (a)). On every supported outcome of the root/test-instrumented control run, for any indexed reads and every HMAC, the run has Finish and warm-up cuts at which every S-FIX7 client-cut receipt holds (with the final erased outcome as Test cut), the final snapshot list is exactly one snapshot, its scope names the tested handle, and its saved native state and platform are the outcome of one supported actual typed coin callback of the control from the warm-up cut. -/
theorem snapshot_run (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      direction position reads packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (finished : (Option Pqxdh.Bytes × Ledger) × Base (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
      (warmed : (Value × Ledger) × Base (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
      (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential) (chosen : Fin 2),
      ReachedAt sharedTag hmac bounds direction position ready.initial
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned)
        finished warmed ((result.1, result.2.1), result.2.2.1.1.1) ∧
      result.2.2.2 = [snapshot] ∧ snapshot.scope.handle = testHandle direction ∧
      ((chosen, snapshot.before.1.1.1.1.1), snapshot.before.1.1.1.1.2) ∈ support
        (((implementation sharedTag hmac ready.initial.created ready.initial.credential (.inl 1)).run warmed.2.1.1.1.1).run
          warmed.2.1.1.1.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨otherReady, normal, started⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started
    sharedTag hmac packet (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.packet_sampled sharedTag hmac packet)
  have sameReady : otherReady = ready := Option.some.inj (normal.symm.trans returned)
  subst otherReady
  have atStart := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned
  unfold RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun at supported
  rw [RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary,
    RegistrationNativePlatformPublicAdapterRecordReachabilityReadSchedule.controlAdversary, interleave_count,
    RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client, count_bind] at supported
  simp only [bind_assoc, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨firstValue, firstCursor⟩, firstState⟩, firstSupport, rest⟩ := supported
  have firstErase := phase_erase sharedTag hmac ready.initial.created ready.initial.credential bounds _ _ 0 _ _ firstSupport
  obtain ⟨application, applied⟩ := finish_some sharedTag hmac bounds ready.initial started _ atStart _ firstErase
  simp only at applied
  subst applied
  dsimp only at rest
  rw [count_bind] at rest
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
  obtain ⟨_, ⟨⟨⟨secondValue, secondCursor⟩, secondState⟩, secondSupport, testSupport⟩, rest⟩ := rest
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test, count_query] at testSupport
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at testSupport
  obtain ⟨afterReads, readsSupport, ⟨testValue, testState⟩, testCall, middleEq⟩ := testSupport
  subst middleEq
  obtain ⟨final, finalSupport, resultSupport⟩ := rest
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at resultSupport
  subst resultSupport
  have secondErase := phase_erase sharedTag hmac ready.initial.created ready.initial.credential bounds _ _ firstCursor firstState _
    secondSupport
  obtain ⟨readsLedger, readsBase, readsSnap⟩ := reads_keep sharedTag hmac ready.initial.created ready.initial.credential _ bounds _
    secondState afterReads readsSupport
  obtain ⟨finalLedger, finalBase, finalSnap⟩ := reads_keep sharedTag hmac ready.initial.created ready.initial.credential _ bounds _
    testState final finalSupport
  have testErase := query_erase sharedTag hmac ready.initial.created ready.initial.credential bounds _ afterReads.2 _ testCall
  rw [readsLedger, readsBase] at testErase
  obtain ⟨_, reached⟩ := reached_at sharedTag hmac bounds direction position valid ready.initial started _ atStart
    ((some application, firstState.1), firstState.2.1.1.1) ((secondValue, secondState.1), secondState.2.1.1.1)
    ((testValue, testState.1), testState.2.1.1.1) firstErase secondErase testErase
  have clean := reached
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clean, _, _⟩ := clean
  have fresh : afterReads.2.1.ledger.test = none := by
    rw [readsLedger]
    exact clean.1
  obtain ⟨selected, coin, middle, lower, handleEq, coinSupport, snapEq⟩ := test_step sharedTag hmac ready.initial.created
    ready.initial.credential _ bounds direction afterReads.2 fresh _ testCall
  obtain ⟨chosen, drawn⟩ := coin_native sharedTag hmac ready.initial.created ready.initial.credential (some selected)
    afterReads.2.2 coin middle coinSupport
  have firstSnap := phase_keep sharedTag hmac ready.initial.created ready.initial.credential _ bounds _ _ (embed_notTest _) 0 _ _
    firstSupport
  have secondSnap := phase_keep sharedTag hmac ready.initial.created ready.initial.credential _ bounds _ _ (embed_notTest _)
    firstCursor firstState _ secondSupport
  refine ⟨((some application, firstState.1), firstState.2.1.1.1), ((secondValue, secondState.1), secondState.2.1.1.1),
    ⟨selected, lower, (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan middle.1.1.1.2).position, middle.1.1⟩,
    chosen, ?_, ?_, handleEq, ?_⟩
  · change ReachedAt sharedTag hmac bounds direction position ready.initial _ _ _ ((testValue, final.2.1), final.2.2.1.1.1)
    rw [finalLedger, finalBase]
    exact reached
  · change final.2.2.2 = _
    rw [finalSnap, snapEq, readsSnap, secondSnap, firstSnap]
    rfl
  · rw [readsBase] at drawn
    exact drawn


/-- Owner/KEM alignment along the unstopped instrumented handler (part (c)): for every adversary, every supported outcome of the root/test-instrumented record handler from the same actual physical packet keeps the client-witness invariant (source origins, ledger consistency and owner/KEM alignment of the native state and of every test snapshot). -/
theorem run_inv (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) {A : Type}
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := control) (KemSK := Unit) .P) A)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : A × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      ready.initial.public.serverKeyId bounds .P) (adversary ready.initial.public)).run
        (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start sharedTag hmac packet ready returned)) →
    RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.Inv (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential result.2 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro supported
  exact PqxdhRecordLiftFlat.support_keep_oracle _
    (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.Inv (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential)
    (fun query current held next called => RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.handler_step
      (Tagged sharedTag hmac) ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      ready.initial.public.serverKeyId bounds query current next held called)
    _ _ (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.initial_inv (Tagged sharedTag hmac) objects ensureInit
      (serverEd hmac) 0 0#u64 () (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      () packet ready returned bounds) result supported

/-- Every test snapshot of every supported outcome of the instrumented handler run is owner/KEM aligned. -/
theorem snapshot_aligned (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) {A : Type}
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := control) (KemSK := Unit) .P) A)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : A × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      ready.initial.public.serverKeyId bounds .P) (adversary ready.initial.public)).run
        (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start sharedTag hmac packet ready returned)) →
    ∀ snapshot ∈ result.2.2.2, RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned (taggedSetup sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential
        snapshot) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro supported
  exact (run_inv sharedTag hmac bounds adversary packet ready returned result supported).2.2.2


/-- Run-trace facts at the tested snapshot of the instrumented fixture run (parts (a), (b) and (c) together). On every supported outcome, for any indexed reads and every HMAC: the run's own Finish and warm-up cuts satisfy every S-FIX7 client-cut receipt; the snapshot list is exactly one snapshot for the tested handle; its native state is the warm-up native state after one supported actual coin callback, which changes only the world primitive counters; the tested sender is ready for the Test record there (S-FIX7 `Ready`); the native state is owner/KEM aligned; and the final public transcript has the registration shape with an accepted PQ key that is the KEM public key of Beacon owner 0 at the snapshot, whose KEM handle is 0 and whose public key is KEM pool row 0. -/
theorem snapshot_facts (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      direction position reads packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (finished : (Option Pqxdh.Bytes × Ledger) × Base (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
      (warmed : (Value × Ledger) × Base (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
      (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential) (chosen : Fin 2),
      ReachedAt sharedTag hmac bounds direction position ready.initial
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned)
        finished warmed ((result.1, result.2.1), result.2.2.1.1.1) ∧
      result.2.2.2 = [snapshot] ∧ snapshot.scope.handle = testHandle direction ∧
      ((chosen, (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot)), snapshot.before.1.1.1.1.2) ∈ support
        (((implementation sharedTag hmac ready.initial.created ready.initial.credential (.inl 1)).run warmed.2.1.1.1.1).run
          warmed.2.1.1.1.2) ∧
      (∃ counts, (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot) = RegistrationNativePlatformOrdinaryExperiment.replaceWorld warmed.2.1.1.1.1
        {warmed.2.1.1.1.1.server.world.world.1 with primitive := (counts, warmed.2.1.1.1.1.server.world.world.1.primitive.2)}) ∧
      RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.Ready direction position (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot) ∧
      RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned (taggedSetup sharedTag hmac) (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot) ∧
      ∃ key owner, RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.Shape
          (taggedSetup sharedTag hmac).source.crypto wire result.2.1.ledger.transcript key ∧
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot).beacons[0]? = some owner ∧ owner.kemPublic = key ∧ owner.kemHandle = 0 ∧
        ∃ pair, (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot).pool.keys[0]? = some pair ∧ pair.1 = key := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨finished, warmed, snapshot, chosen, reached, listed, handled, drawn⟩ :=
    snapshot_run sharedTag hmac bounds direction position reads valid packet ready returned result supported
  have aligned := snapshot_aligned sharedTag hmac bounds _ packet ready returned result supported snapshot
    (by rw [listed]; exact List.mem_singleton_self _)
  obtain ⟨counts, frame⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin.coin_frame sharedTag hmac
    ready.initial.created ready.initial.credential 1 chosen _ _ _ _ drawn
  refine ⟨finished, warmed, snapshot, chosen, reached, listed, handled, drawn, ⟨counts, frame⟩, ?_, aligned, ?_⟩
  all_goals obtain ⟨prefixCut, actual, encoded, fits, prefixSupport, prefixReply, root, _kem, _build, finishSupport, success,
    _finishState, finishLedger, _calls, warmSupport, warm, _clean, _testSupport, tested⟩ := reached
  · exact RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.coin_ready sharedTag hmac ready.initial.created
      ready.initial.credential direction position _ _
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.warm_ready hmac direction position valid actual.1.2
        ((warmed.1, warmed.2.1.1.1.1), warmed.2.1.1.1.2) warm) chosen _ _ drawn
  · obtain ⟨current, normal, _owned, owners, _pool, sessions, consumed⟩ :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready sharedTag hmac packet
    have sameReady : current = ready := Option.some.inj (normal.symm.trans returned)
    subst current
    obtain ⟨encoded', response, _owner, _pending, _oneTime, _token, _pin, _cache, reply', read', _rest⟩ := root
    have sameBytes : encoded' = encoded := by
      have both : (some ⟨encoded', 1#u64⟩ : Option PqxdhServerRegistrationPublication.Response) = some ⟨encoded, 1#u64⟩ :=
        reply'.symm.trans prefixReply
      simp only [Option.some.injEq, PqxdhServerRegistrationPublication.Response.mk.injEq, and_true] at both
      exact both
    subst sameBytes
    obtain ⟨key, owner, shaped, found, ownerKey⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.warm_shape sharedTag hmac bounds direction
        position ready.initial _
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned)
        owners sessions consumed prefixCut finished warmed actual encoded' fits _ prefixSupport prefixReply read' finishSupport
        success finishLedger warmSupport
    have atSnapshot : (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot).beacons[0]? = some owner := by
      unfold RegistrationNativePlatformPublicAdapterLiveFsWitness.native
      rw [frame]
      exact found
    obtain ⟨handle, pair, row, pairKey, _generated⟩ :=
      RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.owner_row (taggedSetup sharedTag hmac) _ aligned 0 owner atSnapshot
    obtain ⟨testChosen, _middle, _platform, emitted, _testDrawn, testEq, _emission, _admissible⟩ := tested
    have ledgerEq : result.2.1 = RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger warmed.1.2 direction
        (decide (testChosen = 1)) emitted.1.1 := congrArg (fun outcome => outcome.1.1.2) testEq
    have appended : result.2.1.ledger.transcript = warmed.1.2.ledger.transcript ++
        [⟨.inr (.test (testHandle direction) RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeft
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRight), emitted.1.1⟩] := by
      rw [ledgerEq]
      rfl
    refine ⟨key, owner, ?_, atSnapshot, ownerKey, handle, pair, row, pairKey.trans ownerKey⟩
    rw [appended]
    exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_append _ _ _ _ key shaped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.run_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.run_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_facts

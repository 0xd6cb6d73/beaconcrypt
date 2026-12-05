-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-! The live forward-secrecy witness exists on the honest fixture run, with the intended target (S4 of the live forward-secrecy non-vacuity controls). On every supported outcome of the root/test-instrumented record reachability control run at the fixture's tested position, for every list of indexed reads, every HMAC, every toy KEM tag and both directions, the concrete witness of the live record event (`LiveFsWitness.witness`, at the fixture budget and with the exact arguments of the final record game) is the record target `(0, 0)` in the tested direction at the tested depth, with Beacon owner 0, linked session token 0, and as blocked values the source lineage of the tested send of the recorded birth of the tested sender. The run also has exactly one admitted Test, for the tested handle. The proof reads the facts already established for the run: the snapshot list is the single Test snapshot, the tested sender is ready there with send counter one below the tested position, Beacon owner 0 holds KEM creation 0 whose key is the accepted PQ key of the registration transcript, the Beacon owner's session is 0 by the transcript shape and the Server peer's captured session is 0 by the session table bound. A reusable assembly lemma (`witness_of`) states the witness value from these facts alone, so a longer run that keeps the snapshot, the transcript prefix and the Test ledger keeps the witness. These statements are the positive side that keeps the paired negative controls from holding vacuously; no probability, freshness or secrecy statement is made. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness
open BeaconcryptCore.Refinement

section Generic
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalCrypto : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalLocal : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
variable [originalContainers : AdapterPublicWrapperRequestMonad.ContainerOperations (AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The source kernel of a tested snapshot is the native kernel of its record owner in the snapshot's saved native state. -/
theorem kernel_native (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration
    created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner snapshot.scope.handle)
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot) := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source
    configuration.view configuration.views setup.joint created credential snapshot.before.1.1.1.1
      snapshot.before.1.1.2.base (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner snapshot.scope.handle)
  change RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot =
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner snapshot.scope.handle)
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot) at actual
  exact actual

end Generic

open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureBudget testPosition testedDepth target
  valid_testPosition testedDepth_lt)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
variable {n : Nat}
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
private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned

/-- The witness value expected on the fixture run: target `(0, 0)` in direction `d` at the tested depth, Beacon owner 0, session token 0, and the blocked lineage of the tested send of `birth`. -/
noncomputable def expected (sharedTag : RootOutput) (hmac : HmacSha512) (d : Direction)
    (birth : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Birth) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness fixtureBudget :=
  { target := target d, owner := 0, tokens := [0],
    blocked := RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked (taggedSetup sharedTag hmac).source birth (testedDepth d) }

/-- Assembly of the witness from run facts (reusable on any run that keeps them). If the first test snapshot of a record trace is for the tested handle of direction `d`, its selected source kernel has send counter equal to the tested depth, its witness session is 0, the public transcript has the registration shape with PQ key `key`, KEM pool row 0 of the snapshot holds `key`, Beacon owner 0 of the snapshot holds KEM creation 0, and the ledger's first admitted test is the tested handle, then the concrete witness at the fixture budget is the expected witness for the selected birth, for every read history. -/
theorem witness_of (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) {Val : Type} :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ (d : Direction) (value : Val × Ledger)
      (trace : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) (Tagged sharedTag hmac) created owned)
      (h : History)
      (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        created owned)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel) (key : PqxdhKemIndCca.MlKem768PublicKey),
      trace.2.head? = some snapshot →
      snapshot.scope.handle = testHandle d →
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) created owned snapshot =
        some (origin, current) →
      current.refined.control.send_sequence.val = testedDepth d →
      RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession (Tagged sharedTag hmac) created owned
        value.2.ledger.transcript snapshot = some 0 →
      RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.Shape
        (taggedSetup sharedTag hmac).source.crypto wire value.2.ledger.transcript key →
      ((RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) created owned snapshot).pool.keys.map
        Prod.fst)[0]? = some key →
      ((RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) created owned snapshot).beacons.map
        RegistrationNativeBeaconFrontend.Owner.kemHandle)[0]? = some 0 →
      value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some (testHandle d) →
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) created owned fixtureBudget value trace h =
        some (expected sharedTag hmac d origin.birth) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro d value trace h snapshot origin current key head handled chosen depth session shaped keyHead heldHead tested
  have linked : RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink (Tagged sharedTag hmac) created owned
      value.2.ledger.transcript snapshot = some ⟨0, 0, 0, 0⟩ := by
    unfold RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink
    rw [session, handled]
    exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_link _ wire _ key shaped d _ _
      keyHead heldHead
  have depthFits : current.refined.control.send_sequence.val <
      RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound fixtureBudget := by
    rw [depth]
    exact testedDepth_lt d
  have acceptFits : (0 : Nat) < fixtureBudget.accept := by decide
  have creationFits : (0 : Nat) < fixtureBudget.capacity := by decide
  have directed : RegistrationNativePlatformPublicAdapterLiveFsWitness.direction (testHandle d) = d := by
    cases d <;> rfl
  unfold RegistrationNativePlatformPublicAdapterLiveFsWitness.witness
  simp only [Option.bind_eq_bind, head, chosen, linked, Option.bind_some, handled, tested, ↓reduceIte,
    depthFits, acceptFits, creationFits, ↓reduceDIte, Option.some.injEq]
  cases d <;> simp only [expected, target, directed, depth]

/-- The Beacon owner's witness session on a registration-shaped transcript is 0. -/
theorem owner_session (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        created owned) (transcript : List PqxdhDeploymentInterface.Entry) (key : PqxdhKemIndCca.MlKem768PublicKey),
      snapshot.scope.handle = testHandle .beaconToServer →
      RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.Shape
        (taggedSetup sharedTag hmac).source.crypto wire transcript key →
      RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession (Tagged sharedTag hmac) created owned transcript snapshot =
        some 0 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro snapshot transcript key handled shaped
  obtain ⟨_, _, _, _, _, _, _, ownerZero⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_fields _ wire transcript key shaped
  unfold RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession
  rw [handled]
  exact ownerZero

/-- The Test ledger of the fixture run: on every supported outcome (any reads, any HMAC, any position), the ledger records one admitted Test for the tested handle. -/
theorem test_ledger (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid d position)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      d position reads packet ready returned)) :
    ∃ bit, result.2.1.ledger.test = some ⟨bit, testHandle d, 1⟩ := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨_finished, warmed, _snapshot, _chosen, reached, _⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_run sharedTag hmac bounds d position reads valid
      packet ready returned result supported
  obtain ⟨_prefixCut, _actual, _encoded, _fits, _prefixSupport, _prefixReply, _root, _kem, _build, _finishSupport, _success,
    _finishState, _finishLedger, _calls, _warmSupport, _warm, _clean, _testSupport, tested⟩ := reached
  obtain ⟨testChosen, _middle, _platform, emitted, _testDrawn, testEq, _emission, _admissible⟩ := tested
  have ledgerEq : result.2.1 = RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger warmed.1.2 d
      (decide (testChosen = 1)) emitted.1.1 := congrArg (fun outcome => outcome.1.1.2) testEq
  exact ⟨decide (testChosen = 1), by rw [ledgerEq]; rfl⟩

/-- Single Test on the fixture run (deliverable `single_test`): on every supported outcome at the tested position, for any reads and any HMAC, the ledger has exactly one admitted Test and its first handle is the tested handle. -/
theorem single_test (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      d (testPosition d) reads packet ready returned)) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest result.2.1 ∧
      result.2.1.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some (testHandle d) := by
  obtain ⟨bit, present⟩ := test_ledger sharedTag hmac bounds d (testPosition d) reads (valid_testPosition d) packet ready returned
    result supported
  refine ⟨?_, ?_⟩
  · unfold RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest
    rw [present]
    rfl
  · rw [present]
    rfl

/-- The live witness on the fixture run, explicit form. On every supported outcome of the instrumented fixture run at the tested position (any reads, any HMAC, any toy KEM tag, either direction), the run's snapshot list is one snapshot for the tested handle whose selected source kernel and recorded origin are `current` and `origin`, with the role-specific root association, send counter equal to the tested depth and sending chain the chain of the tested send of the recorded birth; and for every read history the concrete witness with the final game's arguments is the expected witness for that birth. -/
theorem witness_eq (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      d (testPosition d) reads packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel),
      result.2.2.2 = [snapshot] ∧ snapshot.scope.handle = testHandle d ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.Associated (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot origin ∧
      current.refined.control.send_sequence.val = testedDepth d ∧
      current.refined.send_chain = RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d)) ∧
      ∀ h : History, RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2 h = some (expected sharedTag hmac d origin.birth) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨_finished, warmed, snapshot, _chosen, reached, listed, handled, _drawn, ⟨counts, frame⟩, readyAt, _aligned,
      key, owner, shaped, ownerAt, _ownerKey, ownerHandle, pair, row, pairKey⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.snapshot_facts sharedTag hmac bounds d (testPosition d)
      reads (valid_testPosition d) packet ready returned result supported
  have recorded : snapshot ∈ result.2.2.2 := by
    rw [listed]
    exact List.mem_singleton_self _
  have present : ∃ current, RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel (Tagged sharedTag hmac)
      ready.initial.created ready.initial.credential snapshot = some current ∧
      current.refined.control.send_sequence.val = testedDepth d := by
    rw [kernel_native, handled]
    cases d with
    | beaconToServer =>
      unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.Ready at readyAt
      obtain ⟨holder, _shell, kernel, holderAt, installed, _notMax, next⟩ := readyAt
      refine ⟨kernel, ?_, ?_⟩
      · simp only [testHandle, RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, holderAt, Option.bind_some, installed,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel]
      · have positioned : (testPosition .beaconToServer).val = 2 := rfl
        rw [positioned] at next
        show _ = 1
        omega
    | serverToBeacon =>
      unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.Ready at readyAt
      obtain ⟨server, peer, serverAt, peerAt, _notMax, next⟩ := readyAt
      refine ⟨peer.kernel, ?_, ?_⟩
      · simp only [testHandle, RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, serverAt, Option.bind_some, peerAt,
          Option.map_some]
      · have positioned : (testPosition .serverToBeacon).val = 3 := rfl
        rw [positioned] at next
        show _ = 2
        omega
  obtain ⟨current, live, depth⟩ := present
  obtain ⟨_valid, origin, chosen, associated, _input, chain⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget.initialized (Tagged sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) objects ensureInit
      (serverEd hmac) 0 0#u64 () () packet ready returned bounds .P
      (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) reads ready.initial.public)
      result supported snapshot recorded current live
  have session : RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential result.2.1.ledger.transcript snapshot = some 0 := by
    cases d with
    | beaconToServer =>
      exact owner_session sharedTag hmac ready.initial.created ready.initial.credential snapshot _ key handled shaped
    | serverToBeacon =>
      obtain ⟨prefixCut, _actual, encoded, fits, prefixSupport, _prefixReply, _root, _kem, _build, finishSupport, _success,
        _finishState, _finishLedger, _calls, warmSupport, _warm, _clean, _testSupport, _tested⟩ := reached
      have sameSessions : (RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential snapshot).server.sessions = warmed.2.1.1.1.1.server.sessions := by
        rw [frame]
        exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.replace_sessions _ _
      obtain ⟨_origin, _original, _selected, _entry, tested⟩ :=
        RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.peer_session_cut sharedTag hmac bounds
          .serverToBeacon (testPosition .serverToBeacon) reads packet ready returned result supported prefixCut _finished warmed
          encoded fits prefixSupport finishSupport warmSupport snapshot recorded 1#u64 handled current live sameSessions
      exact tested _
  have keyHead : ((RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential snapshot).pool.keys.map Prod.fst)[0]? = some key := by
    simp only [List.getElem?_map, row, Option.map_some, pairKey]
  have heldHead : ((RegistrationNativePlatformPublicAdapterLiveFsWitness.native (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential snapshot).beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[0]? = some 0 := by
    simp only [List.getElem?_map, ownerAt, Option.map_some, ownerHandle]
  have first := (single_test sharedTag hmac bounds d reads packet ready returned result supported).2
  refine ⟨snapshot, origin, current, listed, handled, chosen, associated, depth, by rw [chain, depth], ?_⟩
  intro h
  exact witness_of sharedTag hmac ready.initial.created ready.initial.credential d (result.1, result.2.1) result.2.2 h snapshot
    origin current key (by rw [listed]; rfl) handled chosen depth session shaped keyHead heldHead first

/-- Witness-some on the fixture run (deliverable `witness_some`). On every supported outcome of the instrumented fixture run at the tested position (any reads, any HMAC, any toy KEM tag, either direction), there is a recorded tested origin such that, for every read history, the concrete witness with the final game's arguments is some `w` with the expected target `target d`, Beacon owner 0, session token list `[0]`, and blocked values the lineage of the tested send of the recorded birth at the tested depth; that birth is the birth selected at the run's single snapshot, and the tested sender's chain at the snapshot is the chain of that tested send. -/
theorem witness_some (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      d (testPosition d) reads packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel),
      result.2.2.2 = [snapshot] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      current.refined.send_chain = RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d)) ∧
      ∀ h : History, ∃ w, RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2 h = some w ∧
        w.target = target d ∧ w.owner = 0 ∧ w.tokens = [0] ∧
        w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked (taggedSetup sharedTag hmac).source origin.birth
          (testedDepth d) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨snapshot, origin, current, listed, _handled, chosen, _associated, _depth, chain, found⟩ :=
    witness_eq sharedTag hmac bounds d reads packet ready returned result supported
  exact ⟨snapshot, origin, current, listed, chosen, chain, fun h => ⟨_, found h, rfl, rfl, rfl, rfl⟩⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.kernel_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.kernel_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.expected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.expected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.owner_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.owner_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.test_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.test_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.single_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.single_test

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_some

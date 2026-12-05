-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-! The indexed reads of the live forward-secrecy non-vacuity controls and their actual replies on the honest fixture run (S6). On every supported outcome of the root/test-instrumented record reachability control run at the fixture positions, for every HMAC and every shared tag, the run is cut into its registration and Finish phase, the single warm-up send and the single Test. The registration and Finish phase issues exactly five public queries (counted through the public ledger transcript), so the reads scheduled at boundary 5 run right after Finish and the reads scheduled at boundary 7 run after the Test. A live read notes its request with the reply of the actual native field read at that moment, and public queries only advance the history clock. The tested snapshot's selected kernel is at the tested depth, with the send chain of its recorded birth (`LiveDisclosureRootRecordTarget.initialized`). The sender's kernel right after Finish has the same recorded root origin: the root table of the source-stage tape is unchanged by the warm-up send, the reads and the Test's coin (`LineageQuietStep.roots_step`), so the Finish-time birth is the snapshot's birth, and its send chain is the send input of that birth at the post-Finish position (0 for the Beacon, 1 for the Server peer). The sender's kernel after the Test is one functional KDF step along the tested send chain, which is the send input one position after the tested depth of the same birth. Consequently the later-read schedule records exactly one observation, the sender's send chain at position tested depth plus one, and the ancestor-read schedule records the sender's send chain at the post-Finish position followed by that later chain. These are statements about the actual run; no premise is added beyond the fixture parameters. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies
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
/-- The source kernel of a record owner in a joint source/root state is the native kernel of that owner in the state's native experiment state. -/
theorem joint_kernel
    (current : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views owner
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential current.1)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner current.1.1.1.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source configuration.view configuration.views setup.joint
    created credential current.1.1.1.1 current.1.1.2.base owner

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The source kernel of a tested snapshot is the native kernel of its record owner in the snapshot's saved native state. -/
theorem snapshot_kernel (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration
    created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner snapshot.scope.handle)
        snapshot.before.1.1.1.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source configuration.view configuration.views setup.joint
    created credential snapshot.before.1.1.1.1 snapshot.before.1.1.2.base
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner snapshot.scope.handle)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A present sender kernel in a maintained joint source/root state recovers its recorded root origin, and its send chain is the send input of that origin's birth at its send counter. -/
theorem sender_origin
    (current : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential current)
    (d : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (present : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel configuration.views
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender d)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential current.1)) = some kernel) :
    ∃ origin, (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan current.1.2
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots
        (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender d) = some origin ∧
      kernel.refined.send_chain = RawCtxSourceChainHandles.chainOf setup.source id
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth
          kernel.refined.control.send_sequence.val) := by
  cases d with
  | beaconToServer =>
    obtain ⟨origin, recorded, _, _, positioned⟩ :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.lookup configuration created credential current
        valid.2 0 kernel present
    exact ⟨origin, recorded, RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.positioned_input setup.source
      origin.birth kernel positioned⟩
  | serverToBeacon =>
    obtain ⟨origin, _, _, recorded, _, _, _, positioned⟩ :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.lookup configuration created credential current
        valid.1 1#u64 kernel present
    exact ⟨origin, recorded, RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.positioned_input setup.source
      origin.birth kernel positioned⟩

end Generic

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
private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave (interleave_count count_bind count_query interleaveCount)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps (phase_erase query_erase)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceTest (test_step coin_native)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceReach (ReachedAt reached_at finish_some)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle warmup)
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence (emitReads)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (testPosition testedDepth sender laterReads ancestorReads)
private abbrev ReadSpec := RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec control Unit

/-- The reads scheduled at a cursor (the read-insertion selector of the record reachability control adversary). -/
def boundary (reads : List (Nat × Request)) (cursor : Nat) : List Request :=
  reads.filterMap fun entry => if entry.1 = cursor then some entry.2 else none

/-- The single warm-up query of the fixture: one Beacon send (Beacon-to-Server) or one Server peer-1 send (Server-to-Beacon). -/
def warmQuery : Direction → Full.Domain
  | .beaconToServer => .inl (.inr (.beaconSend 0 RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload))
  | .serverToBeacon => .inl (.inr (.serverSend 1#u64 RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload))

/-- The warm-up send's reply as the warm-up value. -/
def warmValue : (d : Direction) → (Full + ReadSpec).Range (.inl (warmQuery d)) → Option RawCtxSourceSend.Encrypted
  | .beaconToServer => id
  | .serverToBeacon => id

/-- At the fixture positions the counted read interleaving of the warm-up is the reads at its cursor followed by its single send query. -/
theorem warm_count (d : Direction) (beforeQuery : Nat → List Request) (cursor : Nat) :
    interleaveCount beforeQuery (simulateQ (modeEmbed .P) (warmup d (testPosition d))) cursor = (do
      let _ ← emitReads (base := Full) (beforeQuery cursor)
      let reply ← (Full + ReadSpec).query (.inl (warmQuery d))
      pure (warmValue d reply, cursor + 1)) := by
  cases d
  · change interleaveCount beforeQuery (simulateQ (modeEmbed .P)
      (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop 0
        RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload 1)) cursor = _
    simp only [RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop, pure_bind,
      simulateQ_spec_query, modeEmbed]
    exact count_query _ _ _
  · change interleaveCount beforeQuery (simulateQ (modeEmbed .P)
      (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop 1#u64
        RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload 1)) cursor = _
    simp only [RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop, pure_bind,
      simulateQ_spec_query, modeEmbed]
    exact count_query _ _ _

/-- The record owner of the tested handle is the fixture's sender. -/
theorem owner_handle (d : Direction) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner (testHandle d) = sender d := by
  cases d <;> rfl

/-- At the client cuts of the fixture from a cold native state, the public ledger transcript after Finish has exactly five entries (Create, Bundle, Accept, Build, Finish). -/
theorem finish_length (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (start : Base (n := n) sharedTag hmac initial.created initial.credential) (atStart : start.1.1.1 = (initial.state, ()))
    (owners : initial.state.beacons = []) (sessions : initial.state.server.sessions = [])
    (consumed : initial.state.server.consumed = [])
    (finished : (Option Pqxdh.Bytes × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (warmed : (Value × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (result : (Value × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (reached : ReachedAt sharedTag hmac bounds d position initial start finished warmed result) :
    finished.1.2.ledger.transcript.length = 5 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨prefixCut, actual, encoded, fits, prefixSupport, prefixReply, _, _, _, _, _, _, ledgerEq, _⟩ := reached
  have prefixNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support sharedTag hmac
    initial.created initial.credential bounds RegistrationNativeLedger.empty _ start prefixCut prefixSupport
  rw [congrArg Prod.fst atStart, congrArg Prod.snd atStart] at prefixNative
  obtain ⟨raw, packet, identity, keys, prefixLedger, _⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.prefix_ledger sharedTag hmac initial.created
      initial.credential bounds _ _ _ initial.state owners sessions consumed _ prefixNative ⟨encoded, 1#u64⟩ prefixReply
  have prefixLedger' : prefixCut.1.2.ledger.transcript = _ := prefixLedger
  rw [ledgerEq]
  simp [RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.afterLedger, prefixReply,
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishLedger, RegistrationNativeLedger.record,
    prefixLedger']

/-- A ready sender has a native kernel whose send counter is one below the Test position. -/
theorem ready_kernel (d : Direction) (position : U64) (state : Native n)
    (ready : RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.Ready d position state) :
    ∃ kernel, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d) state = some kernel ∧ kernel.refined.control.send_sequence.val + 1 = position.val := by
  cases d with
  | beaconToServer =>
    obtain ⟨owner, shell, kernel, ownerAt, kernelAt, _, next⟩ := ready
    exact ⟨kernel, by simp [sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, ownerAt, kernelAt, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel], next⟩
  | serverToBeacon =>
    obtain ⟨server, peer, serverAt, peerAt, _, next⟩ := ready
    exact ⟨peer.kernel, by simp [sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, serverAt, peerAt], next⟩

/-- Right after Finish the sender has a native kernel at its post-Finish send counter: 0 for the Beacon, 1 for the Server peer. -/
theorem warm_kernel (hmac : HmacSha512) (d : Direction) (position : U64) (state : Native n)
    (result : ((Option RawCtxSourceSend.Encrypted × Ledger) × Native n) × Unit)
    (warm : RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm.Warm hmac d position state result) :
    ∃ kernel, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d) state = some kernel ∧
      kernel.refined.control.send_sequence.val =
        RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.finishedDepth d := by
  obtain ⟨owner, server, peer, shell, kernel, ownerAt, serverAt, peerAt, kernelAt, _, _, _, beaconSend, _,
    serverSend, _, _⟩ := warm
  cases d with
  | beaconToServer =>
    exact ⟨kernel, by simp [sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, ownerAt, kernelAt, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel], by rw [beaconSend]; rfl⟩
  | serverToBeacon =>
    exact ⟨peer.kernel, by simp [sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, serverAt, peerAt], by rw [serverSend]; rfl⟩

/-- The instrumented warm-up send keeps the recorded root table. -/
theorem warm_roots (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inl (warmQuery d))).run before),
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan result.2.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  cases d
  · exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.send_roots sharedTag hmac created owned
      serverKid bounds (.beaconSend 0 RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) trivial before
  · exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.send_roots sharedTag hmac created owned
      serverKid bounds (.serverSend 1#u64 RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) trivial before

/-- Replies of the indexed reads on the actual fixture run, for every HMAC and shared tag and every read list that schedules nothing before Finish and nothing right before the Test. On every supported outcome of the root/test-instrumented control run the test snapshot list is one snapshot whose selected kernel is at the tested depth with the send chain of its recorded birth; the sender's native kernel right after Finish has the send chain at the post-Finish position of that same birth, and the sender's native kernel after the Test has the send chain one position after the tested depth of that same birth; and the final read history is: the reads scheduled at boundary 5 noted with their replies at the post-Finish native state, then (after clock ticks only) the reads scheduled at boundary 7 noted with their replies at the final native state. -/
theorem run_replies (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (reads : List (Nat × Request))
    (early : ∀ index, index < 5 → boundary reads index = []) (beforeTest : boundary reads 6 = [])
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds d (testPosition d) reads packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel) (finishNative finalNative : Native n) (earlier later : Nat),
      result.2.2.2 = [snapshot] ∧ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      current.refined.control.send_sequence.val = testedDepth d ∧
      current.refined.send_chain = RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d)) ∧
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d) finishNative).map (fun kernel => kernel.refined.send_chain) =
        some (RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.finishedDepth d))) ∧
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d) finalNative).map (fun kernel => kernel.refined.send_chain) =
        some (RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d + 1))) ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential result.2.2 =
        (boundary reads 7).foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
          (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential request finalNative) prior)
          ⟨later, ((boundary reads 5).foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
            (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential request finishNative) prior) ⟨earlier, []⟩).observations⟩ := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨otherReady, normal, started⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started
    sharedTag hmac packet (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.packet_sampled sharedTag hmac packet)
  have sameReady : otherReady = ready := Option.some.inj (normal.symm.trans returned)
  subst otherReady
  obtain ⟨cold, coldNormal, _, owners, _, sessions, consumed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready sharedTag hmac packet
  have sameCold : cold = ready := Option.some.inj (coldNormal.symm.trans returned)
  subst cold
  have atStart := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned
  have whole := supported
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
  have secondErase := phase_erase sharedTag hmac ready.initial.created ready.initial.credential bounds _ _ firstCursor firstState _ secondSupport
  have firstSnap := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_keep sharedTag hmac ready.initial.created ready.initial.credential _
    bounds _ _ (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.embed_notTest _) 0 _ _ firstSupport
  have secondSnap := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_keep sharedTag hmac ready.initial.created ready.initial.credential _
    bounds _ _ (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.embed_notTest _) firstCursor firstState _
    secondSupport
  obtain ⟨readsLedger, readsBase, readsSnap, readsHistory⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.reads_step sharedTag hmac ready.initial.created ready.initial.credential _ bounds _ secondState
    afterReads readsSupport
  obtain ⟨_, finalBase, finalSnap, finalHistory⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.reads_step sharedTag hmac ready.initial.created ready.initial.credential _ bounds _ testState final finalSupport
  have testErase := query_erase sharedTag hmac ready.initial.created ready.initial.credential bounds _ afterReads.2 _ testCall
  rw [readsLedger, readsBase] at testErase
  obtain ⟨_, reached⟩ := reached_at sharedTag hmac bounds d (testPosition d)
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.valid_testPosition d) ready.initial started _ atStart
    ((some application, firstState.1), firstState.2.1.1.1) ((secondValue, secondState.1), secondState.2.1.1.1)
    ((testValue, testState.1), testState.2.1.1.1) firstErase secondErase testErase
  have fiveEntries := finish_length sharedTag hmac bounds d (testPosition d) ready.initial _ atStart owners sessions consumed _ _ _ reached
  obtain ⟨prefixCut, actual, encoded, fits, _, _, _, _, _, _, success, state, _, _, _, warm, clean, testSupport, _⟩ := reached
  -- the cursor after the registration and Finish phase
  have startLedger : (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start sharedTag hmac packet ready returned).1 = RegistrationNativeLedger.empty :=
    congrArg Prod.fst (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start_erase sharedTag hmac packet ready returned)
  have startHistory : RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start sharedTag hmac packet ready returned).2 = ⟨0, []⟩ :=
    congrArg (fun state => state.2.2) (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start_erase sharedTag hmac packet ready returned)
  obtain ⟨_, firstCounted, firstQuiet⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.count_track sharedTag hmac ready.initial.created ready.initial.credential _ bounds _ _ 0 _ _ firstSupport
  have firstInv := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTrace.run_inv sharedTag hmac bounds
    (fun publication => interleaveCount (boundary reads) (simulateQ (modeEmbed .P)
      (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519)
        publication.mldsaPublic publication.serverKeyId)) 0) packet ready returned _ firstSupport
  have consistent := congrArg List.length firstInv.2.1
  rw [List.length_map] at consistent
  change firstState.1.ledger.transcript.length = firstState.1.transcript.length at consistent
  rw [startLedger] at firstCounted
  change firstCursor + RegistrationNativeLedger.empty.transcript.length = 0 + firstState.1.transcript.length at firstCounted
  change firstState.1.ledger.transcript.length = 5 at fiveEntries
  have cursorFive : firstCursor = 5 := by
    simp only [RegistrationNativeLedger.empty, List.length_nil] at firstCounted
    omega
  have firstObs : (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential firstState.2).observations = [] := by
    rw [firstQuiet (fun index _ high => early index (by change index < firstCursor at high; omega)), startHistory]
  -- the warm-up phase: the reads at boundary 5, then the single warm-up send
  rw [warm_count] at secondSupport
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at secondSupport
  obtain ⟨afterReads5, reads5Support, afterSend, sendCall, secondEq⟩ := secondSupport
  simp only [Prod.mk.injEq] at secondEq
  obtain ⟨⟨_, rfl⟩, rfl⟩ := secondEq
  subst cursorFive
  obtain ⟨_, reads5Base, _, reads5History⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.reads_step sharedTag hmac ready.initial.created ready.initial.credential _ bounds _ firstState afterReads5
    reads5Support
  obtain ⟨_, sendObs⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.query_step sharedTag hmac ready.initial.created ready.initial.credential _ bounds (warmQuery d) afterReads5.2 afterSend sendCall
  have sendRoots := warm_roots sharedTag hmac ready.initial.created ready.initial.credential _ bounds d afterReads5.2 afterSend sendCall
  -- the Test: its coin, its snapshot and its read observations
  have fresh : afterReads.2.1.ledger.test = none := by
    rw [readsLedger]
    exact clean.1
  obtain ⟨selected, coin, middle, lower, handleEq, coinSupport, snapEq⟩ := test_step sharedTag hmac ready.initial.created ready.initial.credential _ bounds d afterReads.2
    fresh _ testCall
  obtain ⟨chosen, drawn⟩ := coin_native sharedTag hmac ready.initial.created ready.initial.credential (some selected) afterReads.2.2 coin middle coinSupport
  have coinRoots := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.source_roots sharedTag hmac ready.initial.created ready.initial.credential
    (some selected) (.inl (.inl 1)) trivial afterReads.2.2 (coin, middle) coinSupport
  obtain ⟨_, testObs⟩ := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesSteps.query_step sharedTag hmac ready.initial.created ready.initial.credential _ bounds _ afterReads.2 (testValue, testState) testCall
  -- the snapshot list
  let snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac) ready.initial.created ready.initial.credential :=
    ⟨selected, lower, (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan middle.1.1.1.2).position, middle.1.1⟩
  have listEq : final.2.2.2 = [snapshot] := by
    rw [finalSnap]
    change (testValue, testState).2.2.2 = _
    rw [snapEq, readsSnap]
    change ((secondValue, 5 + 1), afterSend.2).2.2.2 ++ _ = _
    rw [secondSnap]
    change ((some application, 5), firstState).2.2.2 ++ _ = _
    rw [firstSnap]
    rfl
  -- the sender's kernel at the warm-up cut and at the snapshot
  have warmReady := RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.warm_ready hmac d (testPosition d)
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.valid_testPosition d) actual.1.2 _ warm
  obtain ⟨warmKernel, warmAt, warmNext⟩ := ready_kernel d (testPosition d) _ warmReady
  have warmAt' : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d) afterSend.2.2.1.1.1.1.1.1.1 = some warmKernel := warmAt
  obtain ⟨counts, nativeSnap⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin.coin_frame sharedTag hmac ready.initial.created ready.initial.credential 1
    chosen _ _ _ _ drawn
  have snapshotPresent : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot = some warmKernel := by
    rw [snapshot_kernel]
    change RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner selected.handle) middle.1.1.1.1.1.1.1 = some warmKernel
    rw [nativeSnap, RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest.coin_kernel, handleEq, owner_handle]
    rw [readsBase]
    exact warmAt'
  have snapshotMem : snapshot ∈ (testValue, final.2).2.2.2 := by
    change snapshot ∈ final.2.2.2
    rw [listEq]
    exact List.mem_singleton_self _
  obtain ⟨_, origin, chosenEq, _, _, chainEq⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget.initialized
    (Tagged sharedTag hmac) (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) objects ensureInit (serverEd hmac) 0 0#u64 () () packet ready
    returned bounds .P (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) reads
      ready.initial.public) _ whole snapshot snapshotMem warmKernel snapshotPresent
  have snapRoots : (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan snapshot.before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots (sender d) = some origin := by
    have chosen' := chosenEq
    unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected at chosen'
    rw [snapshotPresent] at chosen'
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at chosen'
    obtain ⟨found, recorded, rfl, _⟩ := chosen'
    rw [← owner_handle d, ← handleEq]
    exact recorded
  -- the sender's kernel right after Finish has the same recorded origin
  have finishNativeEq : firstState.2.1.1.1.1.1.1.1 = actual.1.2 := congrArg Prod.fst state
  obtain ⟨finishKernel, finishAt, finishSeq⟩ := warm_kernel hmac d (testPosition d) actual.1.2 _ warm
  have finishAt' : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d)
      firstState.2.1.1.1.1.1.1.1 = some finishKernel := by
    rw [finishNativeEq]
    exact finishAt
  have finishPresent := (joint_kernel (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2.1.1
    (sender d)).trans finishAt'
  obtain ⟨origin0, roots0, finishChain⟩ := sender_origin (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2.1.1 firstInv.1.1.1 d
    finishKernel finishPresent
  have coinRoots' : (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan middle.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan afterReads.2.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots := coinRoots
  have rootsEq : (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan firstState.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan snapshot.before.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots := by
    change _ = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan middle.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots
    rw [coinRoots', readsBase, sendRoots, reads5Base]
  have originEq : origin0 = origin := by
    rw [rootsEq, snapRoots] at roots0
    exact (Option.some.inj roots0).symm
  subst originEq
  -- the sender's kernel after the Test
  have testNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.native_support sharedTag hmac ready.initial.created ready.initial.credential
    bounds _ _ _ _ testSupport
  obtain ⟨warmAgain, finalKernel, warmAgainAt, finalAt, finalChain, _⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest.test_kernel sharedTag hmac ready.initial.created ready.initial.credential bounds d
      (testPosition d) _ clean.1 _ warmReady _ _ testNative
  have sameWarm : warmAgain = warmKernel := Option.some.inj (warmAgainAt.symm.trans warmAt)
  subst sameWarm
  have finalAt' : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (sender d) testState.2.1.1.1.1.1.1.1 = some finalKernel := finalAt
  have seqEq : warmAgain.refined.control.send_sequence.val = testedDepth d := by
    have position : (testPosition d).val = testedDepth d + 1 := by cases d <;> rfl
    omega
  have firstEta : RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2 = ⟨(RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2).position, []⟩ :=
    congrArg (fun observations => (⟨(RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2).position, observations⟩ : History)) firstObs
  refine ⟨snapshot, origin0, warmAgain, firstState.2.1.1.1.1.1.1.1, testState.2.1.1.1.1.1.1.1,
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2).position, (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential testState.2).position, listEq, chosenEq, seqEq, ?_, ?_, ?_, ?_⟩
  · rw [chainEq, seqEq]
  · rw [finishNativeEq, finishAt, Option.map_some, finishChain, finishSeq]
  · rw [finalAt', Option.map_some, finalChain, chainEq, seqEq]
    rfl
  · change RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential final.2.2 = _
    rw [finalHistory]
    have obsTest : (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential testState.2).observations =
        (List.foldl (fun prior request => RegistrationNativePlatformPublicAdapterLiveDisclosure.note request (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential request firstState.2.1.1.1.1.1.1.1) prior)
          ⟨(RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2).position, []⟩ (boundary reads 5)).observations := by
      have stepTest := testObs
      change (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential testState.2).observations = _ at stepTest
      rw [stepTest, readsHistory]
      change (List.foldl _ (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential afterSend.2.2) (boundary reads 6)).observations = _
      rw [beforeTest, List.foldl_nil, sendObs, reads5History]
      change (List.foldl _ (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential firstState.2) (boundary reads 5)).observations = _
      rw [firstEta]
    have historyTest : RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential testState.2 = ⟨(RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential testState.2).position, _⟩ :=
      congrArg (fun observations => (⟨(RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential testState.2).position, observations⟩ : History)) obsTest
    rw [historyTest]
    rfl

/-- A send-chain read whose sender kernel has a given send chain replies with exactly that chain. -/
theorem chain_reply (created : Created) (owned : RegistrationNativeMldsa.Credential control)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (state : Native n) (chain : ratchet.RatchetChain)
    (present : (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner state).map (fun kernel => kernel.refined.send_chain) = some chain) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned (.sendChain owner) state = some (.chain chain) := by
  obtain ⟨kernel, found, same⟩ := Option.map_eq_some_iff.mp present
  show (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner state).map (fun current => (.chain current.refined.send_chain :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret control Unit)) = _
  rw [found, Option.map_some, same]

/-- Replies of the later-read schedule on the actual fixture run, for every HMAC and shared tag: the final read history is exactly one observation, the read of the sender's send chain after the Test, and it returned the send chain one position after the tested depth of the tested snapshot's recorded birth. -/
theorem later_replies (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds d (testPosition d) (laterReads d) packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel) (position : Nat),
      result.2.2.2 = [snapshot] ∧ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      current.refined.control.send_sequence.val = testedDepth d ∧
      current.refined.send_chain = RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d)) ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential result.2.2 = RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.sendChain (sender d))
        (some (.chain (RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d + 1))))) ⟨position, []⟩ := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨snapshot, origin, current, _, finalNative, _, later, listed, chosen, depth, chain, _, finalChain, history⟩ :=
    run_replies sharedTag hmac bounds d (laterReads d)
      (fun index small => by simp [boundary, laterReads]; omega) rfl packet ready returned result supported
  refine ⟨snapshot, origin, current, later, listed, chosen, depth, chain, ?_⟩
  rw [history]
  show RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.sendChain (sender d)) (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential (.sendChain (sender d)) finalNative) ⟨later, []⟩ = _
  rw [chain_reply ready.initial.created ready.initial.credential (sender d) finalNative _ finalChain]

/-- Replies of the ancestor-read schedule on the actual fixture run, for every HMAC and shared tag: the final read history has exactly two observations, the read of the sender's send chain right after Finish, which returned the send chain at the post-Finish position of the tested snapshot's recorded birth, and the read of the sender's send chain after the Test, which returned the send chain one position after the tested depth of that same birth. -/
theorem ancestor_replies (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds d (testPosition d) (ancestorReads d) packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel) (earlier later : Nat),
      result.2.2.2 = [snapshot] ∧ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot = some (origin, current) ∧
      current.refined.control.send_sequence.val = testedDepth d ∧
      current.refined.send_chain = RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d)) ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created ready.initial.credential result.2.2 = RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.sendChain (sender d))
        (some (.chain (RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d + 1)))))
        ⟨later, [(earlier, .sendChain (sender d), some (.chain (RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.finishedDepth d)))))]⟩ := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨snapshot, origin, current, finishNative, finalNative, earlier, later, listed, chosen, depth, chain, finishChain,
    finalChain, history⟩ :=
    run_replies sharedTag hmac bounds d (ancestorReads d)
      (fun index small => by simp [boundary, ancestorReads]; omega) rfl packet ready returned result supported
  refine ⟨snapshot, origin, current, earlier, later, listed, chosen, depth, chain, ?_⟩
  rw [history]
  show RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.sendChain (sender d)) (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential (.sendChain (sender d)) finalNative)
    ⟨later, [(earlier, .sendChain (sender d), RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential (.sendChain (sender d)) finishNative)]⟩ = _
  rw [chain_reply ready.initial.created ready.initial.credential (sender d) finalNative _ finalChain, chain_reply ready.initial.created ready.initial.credential (sender d) finishNative _ finishChain]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.joint_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.joint_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.snapshot_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.snapshot_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.sender_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.sender_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.boundary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warmQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warmQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warmValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warmValue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warm_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warm_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.owner_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.owner_handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.finish_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.finish_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.ready_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.ready_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warm_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warm_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warm_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.warm_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.run_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.run_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.chain_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.chain_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.later_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.later_replies

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.ancestor_replies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReplies.ancestor_replies

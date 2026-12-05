-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original public mode-P control client reaches every valid U64 Test target on its honestly completed session. The actual physical startup packet, source carrier, typed Finish entry, honest Build/KEM/root receipts and complete original Test ledger are retained jointly by the source event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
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
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned






private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control


private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev HighResult (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History)
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

/-- The unchanged original high full-ledger program executes on its actual initialized logged source carrier. -/
noncomputable def highRun (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (before : Base (n := n) sharedTag hmac initial.created initial.credential) : ProbComp (HighResult sharedTag hmac initial) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) initial.created initial.credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) initial.public.serverKeyId bounds .P (controlAdversary direction position initial.public))).run (before, ⟨0, []⟩)

/-- Build, Finish, honest KEM/root provenance and exactly one admitted target Test belong to the same actual source initialization, full logged run and observed physical outcome. -/
def Reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) : Prop :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  ∃ (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n))
    (returned : packet.val.1.ready = some ready) (result : HighResult sharedTag hmac ready.initial),
    packet ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler sharedTag hmac) ∧
    publication = ready.initial.public ∧
    result ∈ support (highRun sharedTag hmac bounds direction position ready.initial
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned)) ∧
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.Reached sharedTag hmac bounds direction position ready.initial
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned) (result.1, result.2.1) ∧
    output = RegistrationNativePlatformPublicAdapterSourceRuntime.embed
      (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential result.2)

/-- The full physical same-run source event used by the named original mode profile. -/
noncomputable def event (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) : Bool :=
  @decide (Reached sharedTag hmac bounds direction position publication output) (Classical.propDecidable _)

/-- Every supported original high source run from its genuine startup packet supplies that same run's physical reachability witness. -/
theorem source_reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64)
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (packet : Packet (n := n) sharedTag hmac)
    (sampled : packet ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler sharedTag hmac))
    (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : HighResult sharedTag hmac ready.initial)
    (supported : result ∈ support (highRun sharedTag hmac bounds direction position ready.initial
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned))) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    Reached sharedTag hmac bounds direction position ready.initial.public
      (RegistrationNativePlatformPublicAdapterSourceRuntime.embed
        (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac)
          ready.initial.created ready.initial.credential result.2)) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨otherReady, normal, started⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started sharedTag hmac packet sampled
  have same : otherReady = ready := Option.some.inj (normal.symm.trans returned)
  subst otherReady
  let before := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned
  have projected := RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.source_client
    sharedTag hmac ready.initial.created ready.initial.credential bounds direction position ready.initial.public
    ready.initial.public.serverKeyId before ⟨0, []⟩
  have actual : (result.1, result.2.1) ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac ready.initial.created ready.initial.credential bounds
        RegistrationNativeLedger.empty (client direction position ready.initial.public) before) := by
    unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom
    change (result.1, result.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) ready.initial.created ready.initial.credential)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
        (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) ready.initial.public.serverKeyId bounds .P)
        (client direction position ready.initial.public)).run RegistrationNativeLedger.empty)).run before)
    rw [← projected, support_map]
    exact ⟨result, supported, rfl⟩
  have reached := RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.client_reached
    sharedTag hmac bounds direction position valid ready.initial started before
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned) (result.1, result.2.1) actual
  exact ⟨packet, ready, returned, result, sampled, rfl, supported, reached, rfl⟩

private theorem profile_true (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64)
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (decision : RegistrationNativeExperiment.Public → Output (n := n) → Bool)
    (observes : ∀ publication output, Reached sharedTag hmac bounds direction position publication output → decision publication output = true) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ outcome ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position) decision).run' ()), outcome = true := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro outcome supported
  rw [StateT.run'_eq, ← RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_source
    sharedTag hmac bounds (controlAdversary direction position) decision] at supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.commonModeProfile,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.commonProfile, StateT.run, support_map] at supported
  obtain ⟨profileResult, execution, outputEq⟩ := supported
  simp only [mem_support_bind_iff] at execution
  obtain ⟨packet, sampled, following⟩ := execution
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, present⟩
  cases choice with
  | none =>
      obtain ⟨ready, returned, _started⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started
        sharedTag hmac ⟨(⟨constructor, none⟩, world), present⟩ sampled
      cases returned
  | some ready =>
      let packet : Packet (n := n) sharedTag hmac := ⟨(⟨constructor, some ready⟩, world), present⟩
      have returned : packet.val.1.ready = some ready := rfl
      rw [support_map] at following
      obtain ⟨result, actual, returnedEq⟩ := following
      have reached := source_reached sharedTag hmac bounds direction position valid packet sampled ready returned result actual
      have accepted := observes ready.initial.public _ reached
      have equal := (congrArg Prod.fst returnedEq).trans outputEq
      exact equal.symm.trans accepted

/-- Every supported outcome of the original named high mode profile satisfies the full physical same-run source reachability event. -/
theorem reached_support (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64)
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ outcome ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position)
      (event sharedTag hmac bounds direction position)).run' ()), outcome = true := by
  classical
  apply profile_true sharedTag hmac bounds direction position valid
  intro publication output reached
  exact decide_eq_true reached

/-- The observed original full ledger contains one admitted first Test, its actual newly emitted target message, and no earlier Test or fresh operation. -/
def TestAdmitted (sharedTag : RootOutput) (hmac : HmacSha512) (direction : Direction) (position : U64)
    (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) : Prop :=
  ∃ (before : Ledger) (bit : Bool) (message : RawCtxSourceSend.Encrypted)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit),
    output.1 = .ok ((some message,
      RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger before direction bit (some message)), objects) ∧
    message.sequence = position ∧ RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.Clean before ∧
    PqxdhRecordLiftIdeal.AdmittedTest (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      publication.serverKeyId before.ledger.transcript (testHandle direction) testLeft testRight

/-- The full same-source reachability event projects to the original exact first-Test ledger admission and actual target record. -/
theorem admission_of_reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n))
    (reached : Reached sharedTag hmac bounds direction position publication output) :
    TestAdmitted sharedTag hmac direction position publication output := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨packet, ready, returned, result, _sampled, rfl, _supported, sourceReached, rfl⟩ := reached
  obtain ⟨prefixCut, finished, warmed, actual, encoded, fits, _prefixSupport, _prefixReply, _root, _kem, _build,
    _finishSupport, _success, _state, _ledger, _calls, _warmSupport, _warm, clean, _testSupport, tested⟩ := sourceReached
  obtain ⟨chosen, middle, platform, emitted, _drawn, testEq, emission, admissible⟩ := tested
  obtain ⟨message, reply, sequence, _pool, _source⟩ := emission
  have values := congrArg (fun packet => packet.1.1) testEq
  let physical := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac)
    ready.initial.created ready.initial.credential result.2
  refine ⟨warmed.1.2, decide (chosen = 1), message, RegistrationNativePlatformPublicAdapterSourceRuntime.objects physical,
    ?_, sequence, clean, admissible⟩
  change RustM.ok (result.1, RegistrationNativePlatformPublicAdapterSourceRuntime.objects physical) = RustM.ok ((some message,
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger warmed.1.2 direction (decide (chosen = 1)) (some message)),
      RegistrationNativePlatformPublicAdapterSourceRuntime.objects physical)
  rw [values, reply]

/-- Original ledger admission is observed directly on the unchanged physical source return and full mode-P ledger. -/
noncomputable def admission_event (sharedTag : RootOutput) (hmac : HmacSha512) (direction : Direction) (position : U64)
    (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) : Bool :=
  @decide (TestAdmitted sharedTag hmac direction position publication output) (Classical.propDecidable _)

/-- Every supported outcome of the original named high mode profile has the one original admitted Test and exact source target in its complete original ledger. -/
theorem test_admitted (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64)
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ outcome ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position)
      (admission_event sharedTag hmac direction position)).run' ()), outcome = true := by
  classical
  apply profile_true sharedTag hmac bounds direction position valid
  intro publication output reached
  exact decide_eq_true (admission_of_reached sharedTag hmac bounds direction position publication output reached)

/-- The exact same-source target event has strictly positive probability under the unchanged original finite source samplers. -/
theorem reached_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64)
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position)
      (event sharedTag hmac bounds direction position)).run' ()] {true} := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P (controlAdversary direction position) (event sharedTag hmac bounds direction position)).run' ())
  have truth := reached_support sharedTag hmac bounds direction position valid _ supported
  rw [truth] at supported
  exact (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp supported

/-- The first valid source Test in either direction needs zero ordinary warm-up and still reaches the full original same-session event. -/
theorem first_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    let position : U64 := match direction with | .beaconToServer => 1#u64 | .serverToBeacon => 2#u64
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position)
      (event sharedTag hmac bounds direction position)).run' ()] {true} := by
  apply reached_positive sharedTag hmac bounds direction
  cases direction <;> unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid <;> decide

/-- The last representable U64 record is emitted by the original Test in both directions, retaining the same full source event. -/
theorem max_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction core.num.U64.MAX)
      (event sharedTag hmac bounds direction core.num.U64.MAX)).run' ()] {true} := by
  apply reached_positive sharedTag hmac bounds direction core.num.U64.MAX
  cases direction <;> unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid <;> decide

#guard_full_output_values reached_support includes [source_reached, RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.client_reached, RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started, RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_source]
#guard_full_output_values test_admitted includes [admission_of_reached, RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.typed_test, RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission.test_emits]
#guard_full_output_values RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.client_reached includes [RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance.prefix_provenance, RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.Reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.Reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.source_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.source_reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.reached_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.reached_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.TestAdmitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.TestAdmitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.admission_of_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.admission_of_reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.admission_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.admission_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.reached_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.reached_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.first_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.first_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.max_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.max_positive

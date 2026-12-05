-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary
/-! The retained-target-key continuation run of the live forward-secrecy non-vacuity controls (S8b, decision #1039). The adversary is the unchanged record reachability control client with no inserted reads (the same `client` through the Test at the tested position), followed by a bind: one more send by the tested sender, the opposite role's actual public raw receive of exactly the returned ciphertext, and then one live read of the receiver's skipped-key slot at the tested position. The run is the same root/test-instrumented record handler from the same actual physical packet as the fixture run, and the game is the literal final-endpoint record game on this adversary. This module states the adversary, run and game, and decomposes every supported run outcome: the prefix is a supported outcome of the fixture run, the ordinary continuation keeps the single Test snapshot and erases to the original logged ordinary run, and the final live read keeps the ledger, the source carrier and the snapshots while appending exactly its native reply to the read history. No freshness or probability statement is made here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun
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
  receiver)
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
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P
private abbrev HighSpec := RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned

/-- The ordinary part of the continuation: one more send by the tested sender with the fixture payload, then, if a ciphertext is returned, the opposite role's public raw receive of exactly those bytes. -/
noncomputable def ordinaryPart : Direction → OracleComp (Ordinary .P) (Option Bool)
  | .beaconToServer => do
      let sent : Option RawCtxSourceSend.Encrypted ← (Ordinary .P).query (.inr (.beaconSend 0 payload))
      match sent with
      | none => pure none
      | some message =>
          if fits : message.ciphertext.length ≤ Usize.max then do
            let received : Bool ← (Ordinary .P).query
              (.inr (.serverRaw (RegistrationNativePlatformOrdinarySourceRouting.plaintext message.ciphertext fits)))
            pure (some received)
          else pure none
  | .serverToBeacon => do
      let sent : Option RawCtxSourceSend.Encrypted ← (Ordinary .P).query (.inr (.serverSend 1#u64 payload))
      match sent with
      | none => pure none
      | some message =>
          if fits : message.ciphertext.length ≤ Usize.max then do
            let received : Bool ← (Ordinary .P).query
              (.inr (.beaconRaw 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext message.ciphertext fits)))
            pure (some received)
          else pure none

/-- The continuation after the Test: the ordinary part, then the live read of the receiver's skipped-key slot at the tested position. -/
noncomputable def continuation (d : Direction) : OracleComp HighSpec (Option Bool) := do
  let received ← simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed .P)
    (simulateQ (modeEmbed .P) (ordinaryPart d))
  let _ ← (HighSpec.query (.inr (.skipped (receiver d) (testPosition d))) : OracleComp HighSpec _)
  pure received

/-- The retained-key adversary: the unchanged record reachability control client (no inserted reads) through the Test at the tested position, then the continuation. -/
noncomputable def retainedAdversary (d : Direction) (publication : RegistrationNativeExperiment.Public) :
    OracleComp HighSpec (Option Bool) := do
  let _ ← RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) [] publication
  continuation d

/-- The instrumented continuation run: the root/test-instrumented record handler on the retained-key adversary, started from the same actual physical packet as the fixture run. -/
noncomputable def retainedRun (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    ProbComp (Option Bool × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential) :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.run sharedTag hmac bounds (retainedAdversary d)
    packet ready returned

/-- The literal final-endpoint game on the retained-key adversary: the live record game of the forward-secrecy skeleton in eligibility mode, at the fixture primitives and budget, with the accept-all filter and the constant guess (the shape of `Fixture.game`). -/
noncomputable def retainedGame (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) : ProbComp Bool :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
  RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged fixtureTag fixtureHmac)
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct fixtureTag fixtureHmac)
    objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds (retainedAdversary d)
    fixtureBudget (fun _ => true) (fun _ => false) () false

/-- Every supported continuation-run outcome extends a supported outcome of the fixture run (no inserted reads) by a supported run of the continuation from its final state. -/
theorem retained_split (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Option Bool × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (retainedRun sharedTag hmac bounds d packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ middle, middle ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
        d (testPosition d) [] packet ready returned) ∧
      result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
        ready.initial.public.serverKeyId bounds .P) (continuation d)).run middle.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  unfold retainedRun RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.run retainedAdversary at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, rest⟩ := supported
  exact ⟨middle, reached, rest⟩

/-- The final live read keeps the ledger, the source carrier and the snapshots, returns the native read of the incoming native state and appends exactly that reply to the read history. -/
theorem read_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (request : Request) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inr request)).run before),
      result.2.1 = before.1 ∧ result.2.2.1.1 = before.2.1.1 ∧ result.2.2.2 = before.2.2 ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned result.2.2 =
        RegistrationNativePlatformPublicAdapterLiveDisclosure.note request
          (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.2.1.1.1.1.1.1.1)
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned before.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation,
    StateT.run, map_pure, mem_support_pure_iff] at supported
  subst supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An embedded ordinary program on the instrumented handler keeps the test snapshots and erases to the original logged run of the same program from the erased incoming ledger and source carrier. -/
theorem ordinary_phase (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (Ordinary .P) A) (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      created.server.server.metadata.sender bounds .P)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed .P) (simulateQ (modeEmbed .P) work))).run before),
      result.2.2.2 = before.2.2 ∧
      ((result.1, result.2.1), result.2.2.1.1.1) ∈ support
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac created owned bounds before.1
          (simulateQ (modeEmbed .P) work) before.2.1.1.1) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  have zero := RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave.zero_insertion (base := Full)
    (simulateQ (modeEmbed .P) work) 0
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.interleave_count] at zero
  simp only [RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.emitReads_nil, pure_bind] at zero
  change _ = simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed .P) (simulateQ (modeEmbed .P) work) at zero
  rw [← zero] at supported
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff]
    at supported
  obtain ⟨counted, countedSupport, rfl⟩ := supported
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_keep sharedTag hmac created owned
      created.server.server.metadata.sender bounds _ _ (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.embed_notTest work)
      0 before counted countedSupport,
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps.phase_erase sharedTag hmac created owned bounds _ _ 0
      before counted countedSupport⟩

/-- Ordinary client runs through the complete-ledger frontend never touch the ledger's Test state. -/
theorem ordinary_test (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (before : RegistrationNativeExperiment.State n Unit control)
    (previous : Unit) (result : ((A × Ledger) × RegistrationNativeExperiment.State n Unit control) × Unit)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom sharedTag hmac
      created owned bounds ledger work before previous)) :
    result.1.1.2.ledger.test = ledger.ledger.test := by
  induction work using OracleComp.inductionOn generalizing ledger before previous result with
  | pure value =>
      rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure, mem_support_pure_iff] at supported
      subst supported
      rfl
  | query_bind selected next ih =>
      rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_query] at supported
      simp only [mem_support_bind_iff] at supported
      obtain ⟨step, _called, following⟩ := supported
      have kept := ih _ _ step.1.2 step.2 result following
      exact kept

private theorem typed_beacon_send (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (index : Nat) (plaintext : Slice U8)
    (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned)
      (RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
        (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr (.beaconSend index plaintext))) :
          OracleComp RegistrationNativeInterface.Spec _))).run before).run previous =
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned
        (.inr (.beaconSend index (TranscriptAuthParts.absSlice plaintext)))).run before).run previous := by
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]

private theorem typed_server_send (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (kid : U64) (plaintext : Slice U8)
    (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned)
      (RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
        (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr (.serverSend kid plaintext))) :
          OracleComp RegistrationNativeInterface.Spec _))).run before).run previous =
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned
        (.inr (.serverSend kid (TranscriptAuthParts.absSlice plaintext)))).run before).run previous := by
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]

private theorem typed_server_raw (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (raw : Slice U8)
    (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned)
      (RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
        (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr (.serverRaw raw))) :
          OracleComp RegistrationNativeInterface.Spec _))).run before).run previous =
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned
        (.inr (.serverRaw (TranscriptAuthParts.absSlice raw)))).run before).run previous := by
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]

private theorem typed_beacon_raw (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (index : Nat) (raw : Slice U8)
    (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned)
      (RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
        (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr (.beaconRaw index raw))) :
          OracleComp RegistrationNativeInterface.Spec _))).run before).run previous =
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac created owned
        (.inr (.beaconRaw index (TranscriptAuthParts.absSlice raw)))).run before).run previous := by
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]

private theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- The ordinary part of the Beacon-to-Server continuation on the actual typed runtime: one typed Beacon send of the fixture payload by owner 0 and, for a returned ciphertext that fits a slice, one typed Server raw receive of exactly its bytes, whose native state is the final one. -/
theorem beacon_part (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit)
    (result : ((Option Bool × Ledger) × RegistrationNativeExperiment.State n Unit control) × Unit)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom sharedTag hmac
      created owned bounds ledger (ordinaryPart .beaconToServer) before previous)) :
    ∃ sent : (Option RawCtxSourceSend.Encrypted × RegistrationNativeExperiment.State n Unit control) × Unit,
      sent ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac
        created owned (.inr (.beaconSend 0 (TranscriptAuthParts.absSlice payload)))).run before).run previous) ∧
      ∀ message, sent.1.1 = some message → message.ciphertext.length ≤ Usize.max →
        ∃ received : (core.option.Option RawCtxWholeOwner.Decrypted × RegistrationNativeExperiment.State n Unit control) × Unit,
          received ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
            sharedTag hmac created owned (.inr (.serverRaw message.ciphertext))).run sent.1.2).run sent.2) ∧
          result.1.2 = received.1.2 := by
  unfold ordinaryPart at supported
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_query, typed_beacon_send] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨sent, sending, following⟩ := supported
  refine ⟨sent, sending, ?_⟩
  intro message returned fits
  have projected : RegistrationNativeInterface.project .P (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore
      (.inr (.beaconSend 0 payload)))) sent.1.1 = sent.1.1 := rfl
  rw [projected, returned] at following
  simp only [dite_eq_left fits] at following
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_query, typed_server_raw,
    plaintext_bytes] at following
  simp only [mem_support_bind_iff] at following
  obtain ⟨received, receiving, rest⟩ := following
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure, mem_support_pure_iff] at rest
  exact ⟨received, receiving, by rw [rest]⟩

/-- The ordinary part of the Server-to-Beacon continuation on the actual typed runtime: one typed Server send of the fixture payload by peer `1` and, for a returned ciphertext that fits a slice, one typed raw receive of exactly its bytes by Beacon owner 0, whose native state is the final one. -/
theorem server_part (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit)
    (result : ((Option Bool × Ledger) × RegistrationNativeExperiment.State n Unit control) × Unit)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom sharedTag hmac
      created owned bounds ledger (ordinaryPart .serverToBeacon) before previous)) :
    ∃ sent : (Option RawCtxSourceSend.Encrypted × RegistrationNativeExperiment.State n Unit control) × Unit,
      sent ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation sharedTag hmac
        created owned (.inr (.serverSend 1#u64 (TranscriptAuthParts.absSlice payload)))).run before).run previous) ∧
      ∀ message, sent.1.1 = some message → message.ciphertext.length ≤ Usize.max →
        ∃ received : (core.option.Option RawCtxWholeOwner.Decrypted × RegistrationNativeExperiment.State n Unit control) × Unit,
          received ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
            sharedTag hmac created owned (.inr (.beaconRaw 0 message.ciphertext))).run sent.1.2).run sent.2) ∧
          result.1.2 = received.1.2 := by
  unfold ordinaryPart at supported
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_query, typed_server_send] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨sent, sending, following⟩ := supported
  refine ⟨sent, sending, ?_⟩
  intro message returned fits
  have projected : RegistrationNativeInterface.project .P (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore
      (.inr (.serverSend 1#u64 payload)))) sent.1.1 = sent.1.1 := rfl
  rw [projected, returned] at following
  simp only [dite_eq_left fits] at following
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_query, typed_beacon_raw,
    plaintext_bytes] at following
  simp only [mem_support_bind_iff] at following
  obtain ⟨received, receiving, rest⟩ := following
  rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure, mem_support_pure_iff] at rest
  exact ⟨received, receiving, by rw [rest]⟩

/-- The continuation from any instrumented state: its ordinary part keeps the test snapshots and erases to the original logged ordinary run, and its final live read keeps the ledger, the source carrier and the snapshots and appends exactly the native read reply of the reached native state to the read history. -/
theorem continuation_steps (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction)
    (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      created.server.server.metadata.sender bounds .P) (continuation d)).run before),
      ∃ phase : Option Bool × RootState (n := n) sharedTag hmac created owned,
        phase.2.2.2 = before.2.2 ∧
        ((phase.1, phase.2.1), phase.2.2.1.1.1) ∈ support
          (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac created owned bounds before.1
            (simulateQ (modeEmbed .P) (ordinaryPart d)) before.2.1.1.1) ∧
        result.2.1 = phase.2.1 ∧ result.2.2.2 = phase.2.2.2 ∧
        RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned result.2.2 =
          RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.skipped (receiver d) (testPosition d))
            (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned
              (.skipped (receiver d) (testPosition d)) phase.2.2.1.1.1.1.1.1.1)
            (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) created owned phase.2.2) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  unfold continuation at supported
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    mem_support_pure_iff] at supported
  obtain ⟨phase, phaseSupport, readResult, readSupport, rfl⟩ := supported
  obtain ⟨kept, erased⟩ := ordinary_phase sharedTag hmac created owned bounds (ordinaryPart d) before phase phaseSupport
  obtain ⟨sameLedger, _sameBase, sameSnapshots, history⟩ := read_step sharedTag hmac created owned
    created.server.server.metadata.sender bounds _ phase.2 readResult readSupport
  exact ⟨phase, kept, erased, sameLedger, sameSnapshots, history⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinaryPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinaryPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.continuation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retained_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retained_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.read_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinary_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinary_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinary_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.ordinary_test

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.beacon_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.beacon_part

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.server_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.server_part

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.continuation_steps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.continuation_steps

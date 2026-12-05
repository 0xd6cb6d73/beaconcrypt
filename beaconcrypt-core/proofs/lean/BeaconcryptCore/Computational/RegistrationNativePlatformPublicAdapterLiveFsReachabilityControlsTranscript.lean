-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach
/-! The registration transcript of the actual record reachability fixture run (S3 of the live forward-secrecy non-vacuity controls). On every supported outcome of the root/test-instrumented run with any indexed reads, the final public ledger transcript starts with the five successful registration entries of `routingTranscript`: the Server's Accept of the published Bundle bytes returned session handle 0, Build of session 0 returned the response that Beacon owner 0 then finished on, and only later entries (warm-up sends, the Test and nothing that changes these first entries) follow. The accepted bytes decode to an Init packet whose identity and public key tuple pass the public accepted-key test of the control, and at the warm-up cut the PQ key of that tuple is the KEM public key of Beacon owner 0. These are the transcript and key facts the live witness reads at session and owner 0; the facts hold for every HMAC. No probability, freshness or secrecy statement is made. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript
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

private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned


open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape (Shape shape_append)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete (afterLedger)
private abbrev Response := PqxdhServerRegistrationPublication.Response

/-- On the actual fixture run, from a cold native state, the cuts of the record reachability client after the registration prefix, Finish and warm-up give a registration-shaped public transcript at the warm-up cut: Create returned owner 0, Bundle of owner 0 returned the published bytes, Accept of those bytes returned session handle 0, Build of session 0 returned the response, Finish of owner 0 on that response succeeded, and only further entries follow. The accepted bytes pass the public accepted-key test, and their PQ key is the KEM public key of Beacon owner 0 in the warm-up native state. -/
theorem warm_shape (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (start : Base (n := n) sharedTag hmac initial.created initial.credential) (atStart : start.1.1.1 = (initial.state, ()))
    (owners : initial.state.beacons = []) (sessions : initial.state.server.sessions = [])
    (consumed : initial.state.server.consumed = [])
    (prefixCut : (Option Response × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (finished : (Option Pqxdh.Bytes × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (warmed : (Value × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (actual : (RustM (Option Pqxdh.Bytes) × Native n) × Unit) (encoded : Pqxdh.Bytes) (fits : encoded.length ≤ Usize.max)
    (responsePacket : registration.ResponsePacket)
    (prefixSupport : prefixCut ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      initial.created initial.credential bounds RegistrationNativeLedger.empty
      (simulateQ (modeEmbed .P) (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize initial.public.identity.ed25519)
        initial.public.mldsaPublic initial.public.serverKeyId)) start))
    (prefixReply : prefixCut.1.1 = some ⟨encoded, 1#u64⟩)
    (responseRead : RegistrationNativeWire.readResponse wire encoded = some responsePacket)
    (finishSupport : finished ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      initial.created initial.credential bounds prefixCut.1.2
      (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits))))) prefixCut.2))
    (success : RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.Success actual)
    (finishLedger : finished.1.2 = afterLedger ((prefixCut.1, prefixCut.2.1.1.1.1), prefixCut.2.1.1.1.2) actual)
    (warmSupport : warmed ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      initial.created initial.credential bounds finished.1.2
      (simulateQ (modeEmbed .P) (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position)) finished.2)) :
    ∃ key owner, Shape (taggedSetup sharedTag hmac).source.crypto wire warmed.1.2.ledger.transcript key ∧
      warmed.2.1.1.1.1.beacons[0]? = some owner ∧ owner.kemPublic = key := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have prefixNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support sharedTag hmac
    initial.created initial.credential bounds RegistrationNativeLedger.empty _ start prefixCut prefixSupport
  rw [congrArg Prod.fst atStart, congrArg Prod.snd atStart] at prefixNative
  obtain ⟨raw, packet, identity, keys, prefixLedger, decoded, verified, owner, ownerAt, ownerKey⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.prefix_ledger sharedTag hmac initial.created
      initial.credential bounds _ _ _ initial.state owners sessions consumed _ prefixNative ⟨encoded, 1#u64⟩ prefixReply
  obtain ⟨called, finishCall, _finishValue, finishState, _calls⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestFinishCall.finish_supported sharedTag hmac initial.created
      initial.credential bounds prefixCut.1.2 encoded fits prefixCut.2 finished finishSupport
  have finishKeeps := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.roster_step sharedTag hmac
    initial.created initial.credential (.inr (.finish 0 (RegistrationNativeWire.readResponse wire encoded))) prefixCut.2.1.1.1.1 called.1.2 prefixCut.2.1.1.1.2 called.2 called.1.1 finishCall
  have warmNative := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support sharedTag hmac
    initial.created initial.credential bounds finished.1.2 _ finished.2 warmed warmSupport
  obtain ⟨⟨tail, warmLedger⟩, warmKeeps⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary.ordinary_frame sharedTag hmac
      initial.created initial.credential bounds finished.1.2 _ finished.2.1.1.1.1 finished.2.1.1.1.2 _ warmNative
  rw [congrArg Prod.fst finishState] at warmKeeps
  obtain ⟨current, currentAt, sameMeta⟩ := RegistrationNativeOwnerRoster.lookup _ _
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.roster_trans _ _ _ finishKeeps warmKeeps)
    0 owner ownerAt
  obtain ⟨application, _owner, _established, _server, _peer, _shell, _kernel, returned, _rest⟩ := success
  refine ⟨keys.pqKey, current, ⟨TranscriptAuthParts.absSlice
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize initial.public.identity.ed25519).to_slice,
    raw, application, initial.public.serverKeyId, ⟨encoded, 1#u64⟩, packet, identity, keys, responsePacket, tail,
    ?_, decoded, verified, responseRead, rfl⟩, currentAt,
    (congrArg RegistrationNativeBeaconFrontend.Owner.kemPublic sameMeta).trans ownerKey.symm⟩
  have prefixLedger' : prefixCut.1.2.ledger.transcript = _ := prefixLedger
  rw [warmLedger, finishLedger]
  simp [afterLedger, prefixReply,
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishLedger, RegistrationNativeLedger.record,
    prefixLedger', returned, RegistrationNativeRawAdapter.resultOption, RegistrationNativeInterface.Entry.erase,
    RegistrationNativeInterface.eraseCommand,
    RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routingTranscript]

/-- Every reached client cut has a registration-shaped final public transcript: the warm-up cut is shaped and the single Test only appends its own entry. -/
theorem reached_shape (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (start : Base (n := n) sharedTag hmac initial.created initial.credential) (atStart : start.1.1.1 = (initial.state, ()))
    (owners : initial.state.beacons = []) (sessions : initial.state.server.sessions = [])
    (consumed : initial.state.server.consumed = [])
    (result : (Value × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (reached : RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.Reached sharedTag hmac bounds direction position
      initial start result) :
    ∃ key, Shape (taggedSetup sharedTag hmac).source.crypto wire result.1.2.ledger.transcript key := by
  obtain ⟨prefixCut, finished, warmed, actual, encoded, fits, prefixSupport, prefixReply, root, _kem, _build,
    finishSupport, success, _state, finishLedger, _calls, warmSupport, _warm, _clean, _testSupport, tested⟩ := reached
  obtain ⟨encoded', response, _owner, _pending, _oneTime, _token, _pin, _cache, reply', read', _rest⟩ := root
  have sameBytes : encoded' = encoded := by
    have both : (some ⟨encoded', 1#u64⟩ : Option Response) = some ⟨encoded, 1#u64⟩ := reply'.symm.trans prefixReply
    simp only [Option.some.injEq, PqxdhServerRegistrationPublication.Response.mk.injEq, and_true] at both
    exact both
  subst sameBytes
  obtain ⟨key, _keyOwner, shaped, _found, _kemKey⟩ := warm_shape sharedTag hmac bounds direction position initial start atStart
    owners sessions consumed prefixCut finished warmed actual encoded' fits _ prefixSupport prefixReply read' finishSupport
    success finishLedger warmSupport
  obtain ⟨chosen, _middle, _platform, emitted, _drawn, testEq, _emission, _admissible⟩ := tested
  have ledgerEq : result.1.2 = RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger warmed.1.2 direction
      (decide (chosen = 1)) emitted.1.1 := congrArg (fun outcome => outcome.1.1.2) testEq
  refine ⟨key, ?_⟩
  have appended : result.1.2.ledger.transcript = warmed.1.2.ledger.transcript ++
      [⟨.inr (.test (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction)
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeft
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRight), emitted.1.1⟩] := by
    rw [ledgerEq]
    rfl
  rw [appended]
  exact shape_append _ _ _ _ key shaped

/-- Every actual physical packet of the control is supported by its startup sampler. -/
theorem packet_sampled (sharedTag : RootOutput) (hmac : HmacSha512) (packet : Packet (n := n) sharedTag hmac) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    packet ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler sharedTag hmac) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have present : packet.val ∈ support (Subtype.val <$> RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
      (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ()) := by
    rw [RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure]
    exact packet.property
  rw [support_map] at present
  obtain ⟨other, sampled, same⟩ := present
  have equal : other = packet := Subtype.ext same
  subst equal
  exact sampled

/-- Every supported outcome of the root/test-instrumented fixture run, with any indexed reads, erases to a reached client run: the same returned value, complete ledger and original carrier satisfy the sequential client cuts of the record reachability fixture. -/
theorem high_reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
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
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.Reached sharedTag hmac bounds direction position ready.initial
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned)
      ((result.1, result.2.1), (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential result.2.2).1) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  let before := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned
  have member : ((result.1, result.2.1), RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace (Tagged sharedTag hmac)
      ready.initial.created ready.initial.credential result.2.2) ∈ support
        (RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.highRun sharedTag hmac bounds direction position reads
          ready.initial before) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun_erase, support_map]
    exact ⟨result, supported, rfl⟩
  have projected : ((result.1, result.2.1), (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace
      (Tagged sharedTag hmac) ready.initial.created ready.initial.credential result.2.2).1) ∈ support
        ((fun outcome => (outcome.1, outcome.2.1)) <$>
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun sharedTag hmac bounds direction position ready.initial before) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.reads_preserve, support_map]
    exact ⟨_, member, rfl⟩
  rw [support_map] at projected
  obtain ⟨original, actualRun, same⟩ := projected
  obtain ⟨otherReady, normal, started⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started
    sharedTag hmac packet (packet_sampled sharedTag hmac packet)
  have sameReady : otherReady = ready := Option.some.inj (normal.symm.trans returned)
  subst otherReady
  have projectedClient := RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.source_client
    sharedTag hmac ready.initial.created ready.initial.credential bounds direction position ready.initial.public
    ready.initial.public.serverKeyId before ⟨0, []⟩
  have actual : (original.1, original.2.1) ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac ready.initial.created
        ready.initial.credential bounds RegistrationNativeLedger.empty
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction position ready.initial.public) before) := by
    unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom
    change (original.1, original.2.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) ready.initial.created ready.initial.credential)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
        (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) ready.initial.public.serverKeyId bounds .P)
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction position ready.initial.public)).run
          RegistrationNativeLedger.empty)).run before)
    rw [← projectedClient, support_map]
    exact ⟨original, actualRun, rfl⟩
  have reached := RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.client_reached
    sharedTag hmac bounds direction position valid ready.initial started before
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned)
    (original.1, original.2.1) actual
  have sameCut : (original.1, original.2.1) = ((result.1, result.2.1),
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential result.2.2).1) := same
  rw [sameCut] at reached
  exact reached

/-- Final registration transcript of the actual fixture run: on every supported outcome of the root/test-instrumented run, for every list of indexed reads and every HMAC, the final public ledger transcript has the registration shape (Accept returned session handle 0 on the published bytes, Build of session 0 and Finish of owner 0 carry the same decodable response, and the accepted bytes pass the public accepted-key test with PQ key `key`), followed only by later entries. -/
theorem final_shape (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      direction position reads packet ready returned)) :
    ∃ key, Shape (taggedSetup sharedTag hmac).source.crypto wire result.2.1.ledger.transcript key := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨current, normal, _owned, owners, _pool, sessions, consumed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready sharedTag hmac packet
  have sameReady : current = ready := Option.some.inj (normal.symm.trans returned)
  subst current
  exact reached_shape sharedTag hmac bounds direction position ready.initial _
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned)
    owners sessions consumed _ (high_reached sharedTag hmac bounds direction position reads valid packet ready returned result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.warm_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.warm_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.reached_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.reached_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.packet_sampled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.packet_sampled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.high_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.high_reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.final_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscript.final_shape

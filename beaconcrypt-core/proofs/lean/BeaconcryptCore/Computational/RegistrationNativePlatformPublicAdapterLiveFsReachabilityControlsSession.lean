-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach
/-! The session that the live forward-secrecy witness reads for the Server-to-Beacon tested handle on the actual fixture run (S3b of the live forward-secrecy non-vacuity controls). For a tested Server peer, the witness takes its session from the private Build capture recorded with the tested root (`LiveFsWitness.testedSession`, `LiveDisclosureRootRecordAuthenticationTarget.entry`). On every supported outcome of the root/test-instrumented fixture run, a capture with an authentication receipt names a session below the length of the native Server session table at the snapshot (`LiveFsReachabilityControlsSessionBound`), and that table has at most one slot at the warm-up cut, which the snapshot state keeps (`LiveFsReachabilityControlsSessionTable.warm_sessions`; the Test's coin callback replaces only the World state, `replace_sessions`). So the captured session handle is 0 and the witness reads session 0. The statements hold for every HMAC and every list of indexed reads. No probability, freshness or secrecy statement is made. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession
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



private abbrev Response := PqxdhServerRegistrationPublication.Response
local notation "native" => RegistrationNativePlatformPublicAdapterLiveFsWitness.native

/-- Replacing the native World state (as the Test's coin callback does) keeps the Server session table. -/
theorem replace_sessions (state : Native n) (world : PqxdhRecordLiftWorld.State n) :
    (RegistrationNativePlatformOrdinaryExperiment.replaceWorld state world).server.sessions = state.server.sessions := rfl

/-- Tested Server-peer session of the actual fixture run. On every supported outcome of the root/test-instrumented fixture run (any indexed reads, any HMAC), at every recorded tested-send snapshot whose handle is a Server peer with a live source kernel and whose native Server session table has at most one slot, the selected birth's private Build capture is `⟨0, some original.registration, some original⟩` and the witness session of the snapshot (`LiveFsWitness.testedSession`) is 0 for every public transcript. -/
theorem peer_session (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      direction position reads packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
      ready.initial.created ready.initial.credential), snapshot ∈ result.2.2.2 →
    ∀ (peer : U64), snapshot.scope.handle = PqxdhDeploymentInterface.Handle.peer peer → ∀ (current : ratchet.concrete.ConcreteRatchetKernel),
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential snapshot = some current →
    (native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot).server.sessions.length ≤ 1 →
    ∃ origin original,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot = some ⟨0, some original.registration, some original⟩ ∧
      ∀ transcript, RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential transcript snapshot = some 0 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro snapshot recorded peer route current present single
  exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionBound.peer_session (Tagged sharedTag hmac)
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) objects ensureInit (serverEd hmac)
    0 0#u64 () () packet ready returned bounds .P
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary direction position reads ready.initial.public)
    result supported snapshot recorded peer route current present single

/-- Tested Server-peer session of the actual fixture run, from the client cuts. Given a supported fixture outcome and a recorded Server-peer snapshot with a live source kernel whose native Server session table equals the one at the warm-up cut of the fixture client (the registration prefix, Finish and warm-up cuts from the actual startup carrier, as retained by `RecordReachabilityTestSourceReach.Reached`), the snapshot's Build capture names session 0 and the witness session is 0 for every public transcript. -/
theorem peer_session_cut (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      direction position reads packet ready returned))
    (prefixCut : (Option Response × Ledger) × Base (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (finished : (Option Pqxdh.Bytes × Ledger) × Base (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (warmed : (Value × Ledger) × Base (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (encoded : Pqxdh.Bytes) (fits : encoded.length ≤ Usize.max)
    (prefixSupport : prefixCut ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      ready.initial.created ready.initial.credential bounds RegistrationNativeLedger.empty
      (simulateQ (modeEmbed .P) (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
        ready.initial.public.mldsaPublic ready.initial.public.serverKeyId))
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned)))
    (finishSupport : finished ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      ready.initial.created ready.initial.credential bounds prefixCut.1.2
      (simulateQ (modeEmbed .P) ((Ordinary .P).query (.inr (.finish 0
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext encoded fits))))) prefixCut.2))
    (warmSupport : warmed ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom sharedTag hmac
      ready.initial.created ready.initial.credential bounds finished.1.2
      (simulateQ (modeEmbed .P) (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position)) finished.2)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
      ready.initial.created ready.initial.credential), snapshot ∈ result.2.2.2 →
    ∀ (peer : U64), snapshot.scope.handle = PqxdhDeploymentInterface.Handle.peer peer → ∀ (current : ratchet.concrete.ConcreteRatchetKernel),
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel (Tagged sharedTag hmac) ready.initial.created
      ready.initial.credential snapshot = some current →
    (native (Tagged sharedTag hmac) ready.initial.created ready.initial.credential snapshot).server.sessions =
      warmed.2.1.1.1.1.server.sessions →
    ∃ origin original,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot = some ⟨0, some original.registration, some original⟩ ∧
      ∀ transcript, RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential transcript snapshot = some 0 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro snapshot recorded peer route current present sameSessions
  obtain ⟨cold, normal, _owned, owners, _pool, sessions, _consumed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready sharedTag hmac packet
  have sameReady : cold = ready := Option.some.inj (normal.symm.trans returned)
  subst cold
  have warmOne := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSessionTable.warm_sessions sharedTag hmac bounds
    direction position ready.initial _
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start_native sharedTag hmac packet ready returned)
    owners sessions prefixCut finished warmed encoded fits prefixSupport finishSupport warmSupport
  rw [← sameSessions] at warmOne
  exact peer_session sharedTag hmac bounds direction position reads packet ready returned result supported snapshot recorded peer
    route current present warmOne

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.replace_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.replace_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.peer_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.peer_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.peer_session_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSession.peer_session_cut

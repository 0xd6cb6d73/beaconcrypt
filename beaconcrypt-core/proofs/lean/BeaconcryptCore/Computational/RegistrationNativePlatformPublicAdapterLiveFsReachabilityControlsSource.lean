-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The actual root/test-instrumented control and the original honest source fixture share the same physical initialization packet and every source callback. Forward erasure removes private instrumentation only and preserves the entire actual disclosure history; the root construction contract is discharged by the control implementation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource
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

private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned

/-- The actual control source internally discharges the original root construction contract for every supplied HMAC. -/
theorem root_correct (sharedTag : RootOutput) (hmac : HmacSha512) :
    PqxdhSecretInputKdf.SourceRootCorrect (taggedSetup sharedTag hmac).source (taggedSetup sharedTag hmac).hmac :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.root_correct hmac

/-- Root/test instrumentation starts from the same actual physical constructor packet as the honest source fixture. -/
noncomputable def start (sharedTag : RootOutput) (hmac : HmacSha512)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial (Tagged sharedTag hmac) objects ensureInit (serverEd hmac)
    0 0#u64 () () packet ready returned

/-- Erasing only the private root/test metadata leaves exactly the original same-packet carrier and empty actual disclosure history. -/
theorem start_erase (sharedTag : RootOutput) (hmac : HmacSha512)
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.erase (Tagged sharedTag hmac) ready.initial.created ready.initial.credential
      (start sharedTag hmac packet ready returned) =
      (RegistrationNativeLedger.empty,
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned, (⟨0, []⟩ : History))) := by
  rfl

/-- The same original fixture and indexed reads execute on the actual root/test-instrumented source carrier with complete retained history. -/
noncomputable def highRun (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    ProbComp (Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
    ready.initial.created ready.initial.credential (root_correct sharedTag hmac) ready.initial.public.serverKeyId bounds .P)
      (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary direction position reads ready.initial.public)).run
        (start sharedTag hmac packet ready returned)

/-- Forward erasure retains every actual original source carrier, full ledger, operation tape and chronological read entry of ReadReach.highRun. -/
theorem highRun_erase (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => ((result.1, result.2.1),
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.eraseTrace (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential result.2.2)) <$>
      highRun sharedTag hmac bounds direction position reads packet ready returned =
    RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.highRun sharedTag hmac bounds direction position reads ready.initial
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have erased := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.program_erase (Tagged sharedTag hmac)
    ready.initial.created ready.initial.credential (root_correct sharedTag hmac) ready.initial.public.serverKeyId bounds .P
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary direction position reads ready.initial.public)
    (start sharedTag hmac packet ready returned)
  rw [start_erase] at erased
  have projected := congrArg (Functor.map (fun result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Legacy
      (n := n) (Tagged sharedTag hmac) ready.initial.created ready.initial.credential => ((result.1, result.2.1), result.2.2))) erased
  have associated := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) ready.initial.created ready.initial.credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) ready.initial.public.serverKeyId bounds .P)
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary direction position reads ready.initial.public)
    RegistrationNativeLedger.empty
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned, (⟨0, []⟩ : History))
  simpa only [highRun, RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.highRun,
    RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.original,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.erase,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program, Functor.map_map, Prod.map_def, id_eq] using projected.trans associated.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.start_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun_erase

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityProjection
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! An actual source run with indexed ignored reads projects forward to the same original carrier, source-operation tape and full ledger. The approved CandidateReached event transports the S6 Build, Finish, KEM, root and Test receipts; actual disclosure history remains in the retained output for FS eligibility. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach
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

open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSchedule (controlAdversary)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProjection (CandidateReached original_candidate same_erasure)
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request

/-- The scheduled original high full-ledger client runs with its complete actual read history. -/
noncomputable def highRun (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (before : Base (n := n) sharedTag hmac initial.created initial.credential) : ProbComp (HighResult sharedTag hmac initial) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) initial.created initial.credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) initial.public.serverKeyId bounds .P (controlAdversary direction position reads initial.public))).run (before, ⟨0, []⟩)

/-- Forward projection of an actual scheduled run preserves the entire actual source carrier, tape and full original ledger. -/
theorem reads_preserve (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (before : Base (n := n) sharedTag hmac initial.created initial.credential) :
    (fun result => (result.1, result.2.1)) <$> highRun sharedTag hmac bounds direction position reads initial before =
      (fun result => (result.1, result.2.1)) <$>
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun sharedTag hmac bounds direction position initial before := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun,
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.source_client]
  unfold highRun RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program
  change (fun result => (result.1, result.2.1)) <$>
    RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.runFrom sharedTag hmac initial.created initial.credential bounds
      initial.public.serverKeyId RegistrationNativeLedger.empty (controlAdversary direction position reads initial.public) before ⟨0, []⟩ = _
  unfold controlAdversary
  exact RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.source_erasure sharedTag hmac initial.created initial.credential bounds
    initial.public.serverKeyId RegistrationNativeLedger.empty _ _ _ 0 before ⟨0, []⟩

/-- The S6 protocol receipts transfer from this same actual source run; no FS eligibility history is replaced. -/
theorem source_reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (packet : Packet (n := n) sharedTag hmac)
    (sampled : packet ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler sharedTag hmac))
    (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : HighResult sharedTag hmac ready.initial)
    (supported : result ∈ support (highRun sharedTag hmac bounds direction position reads ready.initial
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned))) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    CandidateReached sharedTag hmac bounds direction position ready.initial.public
      (RegistrationNativePlatformPublicAdapterSourceRuntime.embed
        (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac)
          ready.initial.created ready.initial.credential result.2)) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  let before := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned
  have projected : (result.1, result.2.1) ∈ support
      ((fun value => (value.1, value.2.1)) <$> highRun sharedTag hmac bounds direction position reads ready.initial before) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [reads_preserve, support_map] at projected
  obtain ⟨original, actual, same⟩ := projected
  have reached := RegistrationNativePlatformPublicAdapterRecordReachabilityTest.source_reached sharedTag hmac bounds direction position valid packet sampled ready returned original actual
  apply (same_erasure sharedTag hmac bounds direction position ready.initial.public _ _ ?_).mpr
  · exact original_candidate sharedTag hmac bounds direction position ready.initial.public _ reached
  · exact congrArg (fun prior => RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
      (RegistrationNativePlatformPublicAdapterSourceRuntime.embed
        (prior.1, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac)
          ready.initial.created ready.initial.credential (prior.2, (⟨0, []⟩ : History))))) same.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.highRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.highRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.reads_preserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.reads_preserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.source_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.source_reached

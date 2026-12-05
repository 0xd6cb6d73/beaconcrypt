-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Original no-read fixture executions keep an empty observation list, while every actual live read appends one request/reply observation. These source controls expose the history projection needed for read insertion without changing the completed source session or its ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl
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






private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

/-- Actual original callbacks only tick the chronological counter; they preserve the existing read-observation list. -/
theorem no_reads_observations (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : Base (n := n) sharedTag hmac created owned) (history : History)
    (result : A × (Base (n := n) sharedTag hmac created owned × History)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) created owned)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec) work)).run (before, history)) →
      result.2.2.observations = history.observations := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro supported
  rw [← QueryImpl.simulateQ_compose] at supported
  induction work using OracleComp.inductionOn generalizing before history result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, middle, later⟩, called, following⟩ := supported
      simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLiveDisclosure.embed,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler,
        StateT.run, support_map] at called
      obtain ⟨packet, _source, same⟩ := called
      cases same
      exact ih packet.1 packet.2 (RegistrationNativePlatformPublicAdapterLiveDisclosure.tick history) result following

/-- Every actual original S6 high run has no read observations. -/
theorem high_no_reads (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (initial : RegistrationNativeExperiment.Initial n Unit control)
    (before : Base (n := n) sharedTag hmac initial.created initial.credential)
    (result : (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History))
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun
      sharedTag hmac bounds direction position initial before)) : result.2.2.observations = [] := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun at supported
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program_no_disclosure] at supported
  exact no_reads_observations sharedTag hmac initial.created initial.credential _ before ⟨0, []⟩ result supported

/-- Literal S6.Reached includes an empty read-observation history in the exact physical source outcome. -/
theorem reached_no_observations (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n))
    (reached : RegistrationNativePlatformPublicAdapterRecordReachabilityTest.Reached sharedTag hmac bounds direction position publication output) :
    output.2.2.2.observations = [] := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  obtain ⟨packet, ready, returned, result, _sampled, _publication, supported, _source, rfl⟩ := reached
  change result.2.2.observations = []
  exact high_no_reads sharedTag hmac bounds direction position ready.initial
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.start sharedTag hmac packet ready returned) result supported

/-- Every original read attempt, including a refused read, creates a nonempty observation history. -/
theorem note_nonempty (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret control Unit)) (history : History) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply history).observations ≠ [] := by
  intro empty
  have length := congrArg List.length empty
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.note, List.length_append,
    List.length_singleton, List.length_nil] at length
  omega

/-- An actual source read keeps the complete physical source carrier but changes the history required by a literal S6 event. -/
theorem read_excludes_literal_reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public)
    (created : Created) (owned : RegistrationNativeMldsa.Credential control)
    (before : Base (n := n) sharedTag hmac created owned) (history : History)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (value : Value × Ledger) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned request before.1.1.1.1
    ¬ RegistrationNativePlatformPublicAdapterRecordReachabilityTest.Reached sharedTag hmac bounds direction position publication
      (RegistrationNativePlatformPublicAdapterSourceRuntime.embed (value,
        RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.physical (Tagged sharedTag hmac) created owned
          (before, RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply history))) := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro reply reached
  exact note_nonempty request reply history (reached_no_observations sharedTag hmac bounds direction position publication _ reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.no_reads_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.no_reads_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.high_no_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.high_no_reads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.reached_no_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.reached_no_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.note_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.note_nonempty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.read_excludes_literal_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadHistoryControl.read_excludes_literal_reached

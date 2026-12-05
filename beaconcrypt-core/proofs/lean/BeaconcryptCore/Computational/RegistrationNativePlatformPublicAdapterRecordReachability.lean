-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Ignored narrow reads are inserted at original high-public query boundaries. Every valid U64 Test target remains reachable on the same actual source carrier and complete ledger, retaining S6 Build/Finish/KEM/root/Test receipts. Only the protocol event abstracts the history coordinate; actual execution and FS eligibility retain every chronological read attempt and reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability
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

/-- The original full-mode control client with ignored reads at the approved high-public query boundaries. -/
noncomputable def controlAdversary (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (publication : RegistrationNativeExperiment.Public) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P) Value :=
  RegistrationNativePlatformPublicAdapterRecordReachabilityReadSchedule.controlAdversary direction position reads publication

/-- Every S6 Build, Finish, honest KEM/root and original admitted-Test receipt is retained; the actual output's full chronological read history is reserved unchanged for FS eligibility. -/
def Reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) : Prop :=
  RegistrationNativePlatformPublicAdapterRecordReachabilityProjection.CandidateReached sharedTag hmac bounds direction position publication output

/-- The original physical source protocol event, with only the analysis history coordinate abstracted as approved. -/
noncomputable def event (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) : Bool :=
  @decide (Reached sharedTag hmac bounds direction position publication output) (Classical.propDecidable _)

/-- Original source admission and the newly emitted exact target remain facts about the actual return and complete original ledger. -/
theorem admission_of_reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n))
    (reached : Reached sharedTag hmac bounds direction position publication output) :
    RegistrationNativePlatformPublicAdapterRecordReachabilityTest.TestAdmitted sharedTag hmac direction position publication output := by
  obtain ⟨history, actual⟩ := reached
  exact RegistrationNativePlatformPublicAdapterRecordReachabilityTest.admission_of_reached sharedTag hmac bounds direction position publication
    (RegistrationNativePlatformPublicAdapterRecordReachabilityProjection.withHistory output history) actual

/-- The final source carrier, tape, return and complete original ledger match the exact original client despite arbitrary ignored reads. -/
theorem reads_preserve (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (before : Base (n := n) sharedTag hmac initial.created initial.credential) :
    (fun result => (result.1, result.2.1)) <$>
      RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.highRun sharedTag hmac bounds direction position reads initial before =
      (fun result => (result.1, result.2.1)) <$>
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.highRun sharedTag hmac bounds direction position initial before :=
  RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.reads_preserve sharedTag hmac bounds direction position reads initial before

private theorem profile_true (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (decision : RegistrationNativeExperiment.Public → Output (n := n) → Bool)
    (observes : ∀ publication output, Reached sharedTag hmac bounds direction position publication output → decision publication output = true) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ outcome ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position reads) decision).run' ()), outcome = true := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro outcome supported
  rw [StateT.run'_eq, ← RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_source
    sharedTag hmac bounds (controlAdversary direction position reads) decision] at supported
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
      have reached := RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.source_reached sharedTag hmac bounds direction position reads valid packet sampled ready returned result actual
      have accepted := observes ready.initial.public _ reached
      have equal := (congrArg Prod.fst returnedEq).trans outputEq
      exact equal.symm.trans accepted

/-- Every supported outcome of the original named high mode profile satisfies the full physical same-run source reachability event. -/
theorem reached_support (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ outcome ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position reads)
      (event sharedTag hmac bounds direction position)).run' ()), outcome = true := by
  classical
  apply profile_true sharedTag hmac bounds direction position reads valid
  intro publication output reached
  exact decide_eq_true reached

/-- The exact same-source target event has strictly positive probability under the unchanged original finite source samplers. -/
theorem reached_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (reads : List (Nat × Request))
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position reads)
      (event sharedTag hmac bounds direction position)).run' ()] {true} := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P (controlAdversary direction position reads) (event sharedTag hmac bounds direction position)).run' ())
  have truth := reached_support sharedTag hmac bounds direction position reads valid _ supported
  rw [truth] at supported
  exact (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp supported

/-- The plain source observer retains its actual return, ledger, objects, backend and source tape; its protocol event is independent of an auxiliary analysis history. -/
noncomputable def plainEvent (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (value : Value × Ledger)
    (stored : RegistrationNativePlatformPublicAdapterSourceEvents.State n Unit Unit Unit) : Bool :=
  event sharedTag hmac bounds direction position publication
    (.ok (value, RegistrationNativePlatformPublicAdapterSourceRuntime.objects stored), stored.backend.1, stored.backend.2, (⟨0, []⟩ : History))

/-- The plain observer is exactly the protocol event on every original physical outcome, including the source failure branches. -/
theorem plain_observer (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) :
    (RegistrationNativePlatformPublicAdapterExecution.observe (plainEvent sharedTag hmac bounds direction position) publication
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1 =
      event sharedTag hmac bounds direction position publication output := by
  classical
  rcases output with ⟨returned, carrier⟩
  cases returned with
  | ok pair =>
      rcases pair with ⟨value, objects⟩
      change event sharedTag hmac bounds direction position publication
        (.ok (value, objects), carrier.1, carrier.2.1, (⟨0, []⟩ : History)) =
        event sharedTag hmac bounds direction position publication (.ok (value, objects), carrier)
      apply congrArg (fun proposition : Prop => @decide proposition (Classical.propDecidable proposition))
      apply propext
      exact RegistrationNativePlatformPublicAdapterRecordReachabilityProjection.same_erasure sharedTag hmac bounds direction position publication _ _ rfl
  | fail error =>
      have absent : ¬ Reached sharedTag hmac bounds direction position publication (.fail error, carrier) := by
        intro reached
        obtain ⟨before, bit, message, objects, normal, _⟩ := admission_of_reached sharedTag hmac bounds direction position publication _ reached
        cases normal
      exact (decide_eq_false absent).symm
  | div =>
      have absent : ¬ Reached sharedTag hmac bounds direction position publication (.div, carrier) := by
        intro reached
        obtain ⟨before, bit, message, objects, normal, _⟩ := admission_of_reached sharedTag hmac bounds direction position publication _ reached
        cases normal
      exact (decide_eq_false absent).symm

/-- The empty read list has the same positive protocol reachability under the unchanged original plain initialized source profile. -/
theorem reached_no_reads (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64)
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterExecution.profile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction position)
      (plainEvent sharedTag hmac bounds direction position)).run' ()] {true} := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have positive := reached_positive (n := n) sharedTag hmac bounds direction position [] valid
  have clients : controlAdversary direction position [] = fun publication => simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := control) (KemSK := Unit) .P)
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction position publication) := by
    funext publication
    exact RegistrationNativePlatformPublicAdapterRecordReachabilityReadSchedule.no_reads direction position publication
  rw [clients] at positive
  have decisions : (fun publication output =>
      (RegistrationNativePlatformPublicAdapterExecution.observe (plainEvent sharedTag hmac bounds direction position) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1) =
      event (n := n) sharedTag hmac bounds direction position := by
    funext publication output
    exact plain_observer sharedTag hmac bounds direction position publication output
  rw [← decisions] at positive
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure] at positive
  exact positive

/-- The first valid target in either direction remains reachable with arbitrary finite indexed read attempts. -/
theorem first_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (reads : List (Nat × Request)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    let position : U64 := match direction with | .beaconToServer => 1#u64 | .serverToBeacon => 2#u64
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position reads)
      (event sharedTag hmac bounds direction position)).run' ()] {true} := by
  apply reached_positive sharedTag hmac bounds direction
  cases direction <;> unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid <;> decide

/-- The last U64 target remains reachable in either direction with arbitrary finite indexed reads, including refused and repeated attempts. -/
theorem max_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (reads : List (Nat × Request)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction core.num.U64.MAX reads)
      (event sharedTag hmac bounds direction core.num.U64.MAX)).run' ()] {true} := by
  apply reached_positive sharedTag hmac bounds direction core.num.U64.MAX
  cases direction <;> unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid <;> decide

#guard_full_output_values reached_support includes [RegistrationNativePlatformPublicAdapterRecordReachabilityReadReach.source_reached, RegistrationNativePlatformPublicAdapterRecordReachabilityReadFrontend.source_erasure, RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence.source_sequence, RegistrationNativePlatformPublicAdapterRecordReachabilityTest.source_reached, RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_source]
#guard_full_output_values reached_no_reads includes [RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure, plain_observer, reached_positive]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.Reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.Reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.admission_of_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.admission_of_reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reads_preserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reads_preserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reached_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reached_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reached_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reached_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.plainEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.plainEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.plain_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.plain_observer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reached_no_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.reached_no_reads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.first_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.first_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.max_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.max_positive

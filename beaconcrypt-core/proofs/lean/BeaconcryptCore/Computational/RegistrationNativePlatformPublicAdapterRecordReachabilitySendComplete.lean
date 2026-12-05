-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original honest public client reaches every valid ordinary send position in both directions under the unchanged tagged control samplers. Exact full-ledger and poststate correspondence and strict positivity accompany the retained initially paired send-prefix invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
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


open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom run_bind run_pure run_ordinary sendCount Valid sends client)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix (created_run finish_run response_fits)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach (Sent sends_installed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete (finishOutcomes finish_success)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux (finishClient finishLedger)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen (Success finish_callback)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
private abbrev Response := PqxdhServerRegistrationPublication.Response
private abbrev PrefixResult (n : Nat) := ((Option Response × Ledger) × Native n) × Unit
private abbrev FinishResult (n : Nat) := (RustM (Option Pqxdh.Bytes) × Native n) × Unit
private abbrev SendResult (n : Nat) := ((Option RawCtxSourceSend.Encrypted × Ledger) × Native n) × Unit
private abbrev Outcome (n : Nat) := Option (Created × PrefixResult n × FinishResult n × SendResult n)

/-- The exact ledger already reached by the original public Finish, before any further ordinary call. -/
def afterLedger (before : PrefixResult n) (after : FinishResult n) : Ledger :=
  before.1.1.1.elim before.1.1.2 (fun response => finishLedger before.1.1.2 response after.1.1)

/-- The literal completed prefix followed by the original ordinary send frontend on its existing full ledger and source poststate. -/
noncomputable def outcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) : ProbComp (Outcome n) := do
  let prior ← finishOutcomes (n := n) sharedTag hmac bounds
  match prior with
  | none => pure none
  | some (created, before, after) =>
    let sent ← runFrom sharedTag hmac created credential bounds (afterLedger before after) (sends direction position) after.1.2 after.2
    pure (some (created, before, after, sent))

/-- Full public return, complete ledger and every native/platform poststate after the requested ordinary sends. -/
def sendProjection (outcome : Outcome n) : Option (SendResult n) := outcome.map fun (_, _, _, result) => result

/-- The original source startup and original ordinary public client, with all source poststates and ledger retained. -/
noncomputable def sourceOutcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) : ProbComp (Option (SendResult n)) := do
  let started ← RegistrationNativeExperiment.start (n := n) (taggedSetup sharedTag hmac) control ensureInit 0 0#u64
  match started with
  | none => pure none
  | some initial =>
    let result ← runFrom sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty
      (client direction position initial.public) initial.state ()
    pure (some result)

/-- Unconditional source/public correspondence keeps the exact prefix ledger, each actual send entry and every complete poststate. -/
theorem source_outcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) :
    sendProjection <$> outcomes (n := n) sharedTag hmac bounds direction position = sourceOutcomes sharedTag hmac bounds direction position := by
  unfold outcomes finishOutcomes sourceOutcomes
  rw [created_run]
  simp only [map_bind, bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro initialized started
  obtain ⟨initial, rfl, owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [bind_assoc, pure_bind, client]
  rw [run_bind, finish_run]
  simp only [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro before called
  have reached : some (initial.created, before) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds) := by
    rw [created_run]
    simp only [mem_support_bind_iff]
    refine ⟨some initial, started, ?_⟩
    simp only [mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨before, called, rfl⟩
  obtain ⟨receipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt
    sharedTag hmac bounds initial.created before reached
  have fits := response_fits receipt.decoded
  simp only [receipt.reply, ite_eq_left fits, owned, map_bind, map_pure, bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support
  intro after finished
  obtain ⟨application, owner, established, server, peer, shell, kernel, reply, _rest⟩ :=
    finish_callback sharedTag hmac bounds initial.created before reached _ receipt.reply after finished
  simp only [reply, RegistrationNativeRawAdapter.resultOption, afterLedger, receipt.reply,
    Option.elim_some, sendProjection, Option.map_some]

/-- Both installed roles and the exact target send-prefix invariant on the same original completed session. -/
def Reached (hmac : HmacSha512) (direction : Direction) (position : U64) (outcome : Outcome n) : Prop :=
  ∃ created before after result, outcome = some (created, before, after, result) ∧
    Success after ∧ Sent hmac direction position after.1.2 result ∧
    RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.Recorded direction result

/-- Every supported original fixture outcome reaches the requested valid ordinary source position. -/
theorem sends_reach (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position) :
    ∀ outcome ∈ support (outcomes (n := n) sharedTag hmac bounds direction position), Reached hmac direction position outcome := by
  intro outcome supported
  unfold outcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨prior, completed, following⟩ := supported
  obtain ⟨created, before, after, normal, success⟩ := finish_success sharedTag hmac bounds prior completed
  rw [normal] at following
  simp only [mem_support_bind_iff, mem_support_pure_iff] at following
  obtain ⟨result, sent, rfl⟩ := following
  exact ⟨created, before, after, result, rfl, success,
    sends_installed sharedTag hmac bounds direction position valid created after success (afterLedger before after) result sent,
    RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.sends_recorded sharedTag hmac created credential bounds
      direction position valid (afterLedger before after) after.1.2 after.2 result sent⟩

/-- Exact complete source event for the selected ordinary target and initially paired session. -/
noncomputable def event (hmac : HmacSha512) (direction : Direction) (position : U64) (outcome : Outcome n) : Bool :=
  @decide (Reached hmac direction position outcome) (Classical.propDecidable _)

/-- The strong same-session ordinary target event has positive probability under the unchanged original finite samplers. -/
theorem sends_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position) :
    0 < 𝒟[event hmac direction position <$> outcomes (n := n) sharedTag hmac bounds direction position] {true} := by
  classical
  apply (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp
  rw [support_map]
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    (outcomes (n := n) sharedTag hmac bounds direction position)
  exact ⟨_, supported, decide_eq_true (sends_reach sharedTag hmac bounds direction position valid _ supported)⟩

/-- The original high public client makes exactly the ordinary commands, with no read/test/fresh call added. -/
noncomputable def publicClient (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P)
      (Option RawCtxSourceSend.Encrypted) :=
  simulateQ (embed (mldsa := control) (KemSK := Unit) .P) (client direction position publication)

/-- The actual high modeProfile agrees with the original appended public source client for every value-and-complete-ledger observer. -/
theorem observed (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (decision : Option RawCtxSourceSend.Encrypted × Ledger → Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P (publicClient direction position)
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => decision value) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1)).run () =
      (fun outcome => (outcome.any fun result => decision result.1.1, ())) <$> sourceOutcomes (n := n) sharedTag hmac bounds direction position := by
  refine (congrArg (fun profile => StateT.run profile ())
    (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source_ordinary (n := n) sharedTag hmac 0 0#u64 bounds .P
      (client direction position) decision)).trans ?_
  unfold RegistrationNativePlatformOrdinaryExperiment.profile sourceOutcomes
  simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
  apply bind_congr
  intro initialized
  cases initialized with
  | none => simp only [StateT.run_pure, map_pure, Option.any_none]
  | some initial =>
    simp only [StateT.run_map, Functor.map_map, Option.any_some, run_ordinary]

/-- The actual named high public profile publishes the requested source sequence with strictly positive probability. -/
theorem public_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P (publicClient direction position)
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe
        (fun _ value _ => value.1.any (fun message => decide (message.sequence = position))) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1)).run' ()] {true} := by
  classical
  apply (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp
  rw [StateT.run'_eq, observed sharedTag hmac bounds direction position (fun value => value.1.any (fun message => decide (message.sequence = position))),
    ← source_outcomes]
  simp only [Functor.map_map, support_map]
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    (outcomes (n := n) sharedTag hmac bounds direction position)
  obtain ⟨created, before, after, result, normal, _complete, sent, _logged⟩ :=
    sends_reach sharedTag hmac bounds direction position valid _ supported
  obtain ⟨owner, server, peer, shell, kernel, message, _owner, _server, _peer, _kernel, _shell, _pairedSend, _pairedReceive,
    _beaconSend, _beaconReceive, _serverSend, _serverReceive, reply, sequence, _prefix⟩ := sent
  refine ⟨_, supported, ?_⟩
  rw [normal]
  simp only [sendProjection, Option.map_some, Option.any_some, reply, sequence, decide_true]

/-- Each direction has a positive original source run at the non-first position two. -/
theorem nonfirst_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) :
    0 < 𝒟[event hmac direction 2#u64 <$> outcomes (n := n) sharedTag hmac bounds direction 2#u64] {true} := by
  apply sends_positive sharedTag hmac bounds direction 2#u64
  cases direction <;> unfold Valid <;> decide

/-- The last representable source position is included in both directions. -/
theorem max_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) :
    0 < 𝒟[event hmac direction core.num.U64.MAX <$> outcomes (n := n) sharedTag hmac bounds direction core.num.U64.MAX] {true} := by
  apply sends_positive sharedTag hmac bounds direction core.num.U64.MAX
  cases direction <;> unfold Valid <;> decide

#guard_full_output_values sends_reach includes [RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.sends_recorded, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finish_success, RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach.sends_installed]
#guard_full_output_values source_outcomes includes [RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.finish_run, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.finish_callback, RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_bind]
#guard_full_output_values public_positive includes [observed, source_outcomes, sends_reach, RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported]
#guard_full_output_values max_positive includes [RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux.prefix_available]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.afterLedger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.afterLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.outcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sendProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sendProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sourceOutcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sourceOutcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.source_outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.source_outcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.Reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.Reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sends_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sends_reach

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sends_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.sends_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.publicClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.publicClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.public_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.public_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.nonfirst_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.nonfirst_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.max_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete.max_positive

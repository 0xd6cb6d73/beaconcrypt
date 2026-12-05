-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original honest source prefix, approved warm-up and one original Test retain their actual same-session cuts. Every valid U64 target is emitted by that Test, with the accepted honest KEM/root provenance and original ledger admission. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core embed modeEmbed)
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

open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle testLeft testRight testLeftSlice testRightSlice test_messages_admissible test_source_bytes test)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend (runFrom handler)



open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (Valid)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm (Warm warmup_installed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady (warm_ready)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger (Clean ordinary_clean)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance (RootProvenance KemProvenance prefix_provenance)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission (Emitted test_emits)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix (finish_clean)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete (finishOutcomes finish_success)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete (afterLedger)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen (Success)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (warmup)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
private abbrev Response := PqxdhServerRegistrationPublication.Response
private abbrev PrefixResult (n : Nat) := ((Option Response × Ledger) × Native n) × Unit
private abbrev FinishResult (n : Nat) := (RustM (Option Pqxdh.Bytes) × Native n) × Unit
private abbrev Result (n : Nat) := ((Option RawCtxSourceSend.Encrypted × Ledger) × Native n) × Unit
private abbrev SendResult (n : Nat) := (Option RawCtxSourceSend.Encrypted × Native n) × Unit
private abbrev Outcome (n : Nat) := Option (Created × PrefixResult n × FinishResult n × Result n × Result n)

/-- The exact original Test receipt retains its actual coin state, successful source target, one full ledger entry and original admission predicate. -/
def Tested (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (direction : Direction) (position : U64) (before result : Result n) : Prop :=
  ∃ (chosen : Fin 2) (middle : Native n) (platform : Unit) (emitted : SendResult n),
    ((chosen, middle), platform) ∈ support (((implementation sharedTag hmac created credential (.inl 1)).run before.1.2).run before.2) ∧
    result = (((emitted.1.1, RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger before.1.1.2 direction
      (decide (chosen = 1)) emitted.1.1), emitted.1.2), emitted.2) ∧
    Emitted hmac direction position middle emitted ∧
    PqxdhRecordLiftIdeal.AdmittedTest (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      created.server.server.metadata.sender before.1.1.2.ledger.transcript (testHandle direction) testLeft testRight

/-- Actual original source execution retains the same successful Finish, ordinary predecessor prefix and new Test result. -/
noncomputable def outcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) : ProbComp (Outcome n) := do
  let prior ← finishOutcomes (n := n) sharedTag hmac bounds
  match prior with
  | none => pure none
  | some (created, before, after) =>
    let warmed ← RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom sharedTag hmac created credential bounds
      (afterLedger before after) (warmup direction position) after.1.2 after.2
    let result ← runFrom sharedTag hmac created credential bounds warmed.1.1.2 (test direction) warmed.1.2 warmed.2
    pure (some (created, before, after, warmed, result))

/-- The same honestly completed session, honest Build/KEM/root receipts, approved predecessor prefix and exactly one original Test are retained jointly. -/
def Reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (outcome : Outcome n) : Prop :=
  ∃ created before after warmed result, outcome = some (created, before, after, warmed, result) ∧
    some (created, before) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds) ∧
    RootProvenance sharedTag hmac created before ∧ KemProvenance sharedTag hmac (some before) ∧
    Nonempty (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceipt sharedTag hmac created before) ∧
    Success after ∧ Warm hmac direction position after.1.2 warmed ∧ Clean warmed.1.1.2 ∧
    Tested sharedTag hmac created direction position warmed result

private theorem finish_prefix (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (before : PrefixResult n) (after : FinishResult n)
    (supported : some (created, before, after) ∈ support (finishOutcomes (n := n) sharedTag hmac bounds)) :
    some (created, before) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds) := by
  unfold finishOutcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨prior, earlier, following⟩ := supported
  cases prior with
  | none => simp only [mem_support_pure_iff, reduceCtorEq] at following
  | some prior =>
      obtain ⟨otherCreated, previous⟩ := prior
      cases replied : previous.1.1.1 with
      | none => simp only [replied, mem_support_pure_iff, reduceCtorEq] at following
      | some response =>
          simp only [replied, mem_support_bind_iff, mem_support_pure_iff] at following
          obtain ⟨finished, _called, same⟩ := following
          cases same
          exact earlier

/-- Every supported actual original source fixture reaches the requested valid Test target with its full same-session source and ledger receipts. -/
theorem reached (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position) :
    ∀ outcome ∈ support (outcomes (n := n) sharedTag hmac bounds direction position),
      Reached sharedTag hmac bounds direction position outcome := by
  intro outcome supported
  unfold outcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨prior, completed, following⟩ := supported
  obtain ⟨created, before, after, normal, success⟩ := finish_success sharedTag hmac bounds prior completed
  have actualFinish : some (created, before, after) ∈ support (finishOutcomes (n := n) sharedTag hmac bounds) := normal ▸ completed
  rw [normal] at following
  simp only [mem_support_bind_iff, mem_support_pure_iff] at following
  obtain ⟨warmed, warmedSupport, result, testedSupport, rfl⟩ := following
  have warm := warmup_installed sharedTag hmac bounds direction position valid created after success (afterLedger before after) warmed warmedSupport
  have clean := ordinary_clean sharedTag hmac created credential bounds (afterLedger before after)
    (finish_clean sharedTag hmac bounds created before after actualFinish) (warmup direction position) after.1.2 after.2 warmed warmedSupport
  have tested := test_emits sharedTag hmac created credential bounds direction position warmed.1.1.2 clean warmed.1.2
    (warm_ready hmac direction position valid after.1.2 warmed warm) warmed.2 result testedSupport
  have prefixSupport := finish_prefix sharedTag hmac bounds created before after actualFinish
  obtain ⟨root, kem, build⟩ := prefix_provenance sharedTag hmac bounds created before prefixSupport
  exact ⟨created, before, after, warmed, result, rfl, prefixSupport, root, kem, build, success, warm, clean, tested⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.Tested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.Tested

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.outcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.Reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.Reached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.reached

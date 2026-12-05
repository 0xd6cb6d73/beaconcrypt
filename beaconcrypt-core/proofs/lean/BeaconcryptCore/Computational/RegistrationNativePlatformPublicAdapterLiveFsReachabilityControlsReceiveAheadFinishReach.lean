-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach
/-! The session description of the receive-ahead continuation on the actual post-Test states of the honest S-FIX7 fixture run. The run object is `RecordReachabilityTestReach.outcomes` at the fixture positions (Beacon to Server: Test at sequence `2`; Server to Beacon: Test at sequence `3`): the actual startup and registration prefix, the actual typed Finish, the approved ordinary warm-up (one send in either direction), and the one original Test, whose coin is followed by one send of the selected sender. Given the Finish-level facts `Opened` on every supported Finish outcome (`OpenedClaim`), every supported outcome's post-Test native state satisfies the session with offset `2`: the sender is two functional KDF steps ahead of the receiver's receive chain and two counter positions ahead, and the receiver is untouched since Finish. These hold for every shared KEM tag, HMAC and fresh bounds of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession
  (Session Opened session_base coin_session beacon_send_session server_send_session beacon_loop_session server_loop_session)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual beacon_compile server_compile)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (run_typed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger (ordinary_clean)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix (finish_clean)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete (finishOutcomes finish_success)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete (afterLedger)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (warmup warmupCount test_message_shape)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
variable {n : Nat}

/-- The fixture's Test positions: the Beacon's second record and the Server's third record. -/
def testPosition : Direction → U64
  | .beaconToServer => 2#u64
  | .serverToBeacon => 3#u64

/-- The Finish-level facts hold on every supported actual Finish outcome of the fixture. -/
def OpenedClaim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) : Prop :=
  ∀ created before after, some (created, before, after) ∈ support (finishOutcomes (n := n) sharedTag hmac bounds) →
    Opened after.1.2

private theorem warmup_one (direction : Direction) : warmupCount direction (testPosition direction) = 1 := by
  cases direction <;> rfl

/-- On every supported outcome of the actual fixture run at the fixture position, the post-Test native state carries the session at offset two, given the Finish-level facts. -/
theorem reached_session (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (opened : OpenedClaim (n := n) sharedTag hmac bounds) :
    ∀ outcome ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.outcomes (n := n) sharedTag hmac bounds
      direction (testPosition direction)),
      ∃ created before after warmed result, outcome = some (created, before, after, warmed, result) ∧
        Session hmac direction 2 result.1.2 := by
  intro outcome supported
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.outcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨prior, completed, following⟩ := supported
  obtain ⟨created, before, after, normal, success⟩ := finish_success sharedTag hmac bounds prior completed
  have actualFinish : some (created, before, after) ∈ support (finishOutcomes (n := n) sharedTag hmac bounds) := normal ▸ completed
  rw [normal] at following
  simp only [mem_support_bind_iff, mem_support_pure_iff] at following
  obtain ⟨warmed, warmedSupport, result, testedSupport, rfl⟩ := following
  refine ⟨created, before, after, warmed, result, rfl, ?_⟩
  have base := session_base hmac direction after success (opened created before after actualFinish)
  have clean := ordinary_clean sharedTag hmac created credential bounds (afterLedger before after)
    (finish_clean sharedTag hmac bounds created before after actualFinish) (warmup direction (testPosition direction))
    after.1.2 after.2 warmed warmedSupport
  have actualSupport : (warmed.1.1.1, (warmed.1.2, warmed.2)) ∈ support
      ((simulateQ (actual sharedTag hmac created credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P)
          (warmup direction (testPosition direction))))).run (after.1.2, after.2)) := by
    rw [← run_typed sharedTag hmac created credential bounds (afterLedger before after) (warmup direction (testPosition direction))
      after.1.2 after.2, support_map]
    exact ⟨warmed, warmedSupport, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.run_test sharedTag hmac created credential bounds
    warmed.1.1.2 clean.1 direction warmed.1.2 warmed.2] at testedSupport
  simp only [mem_support_bind_iff] at testedSupport
  obtain ⟨⟨⟨chosen, middle⟩, platform⟩, drawn, following⟩ := testedSupport
  have shape := test_message_shape (decide (chosen = 1))
  cases direction with
  | beaconToServer =>
      simp only [mem_support_bind_iff, mem_support_pure_iff] at following
      obtain ⟨emitted, sent, rfl⟩ := following
      simp only [warmup, beacon_compile] at actualSupport
      have warm := beacon_loop_session sharedTag hmac created credential (TranscriptAuthParts.absSlice payload) (by decide)
        (by decide) 0 after.1.2 base _ (by rw [warmup_one]; omega) _ actualSupport
      rw [warmup_one] at warm
      have coined := coin_session sharedTag hmac created credential .beaconToServer _ 1 chosen warmed.1.2 middle warm
        warmed.2 platform drawn
      exact beacon_send_session sharedTag hmac created credential _ shape.1 shape.2 (0 + 1) (by omega) middle coined
        platform emitted sent
  | serverToBeacon =>
      simp only [mem_support_bind_iff, mem_support_pure_iff] at following
      obtain ⟨emitted, sent, rfl⟩ := following
      simp only [warmup, server_compile] at actualSupport
      have warm := server_loop_session sharedTag hmac created credential (TranscriptAuthParts.absSlice payload) (by decide)
        (by decide) 0 after.1.2 base _ (by rw [warmup_one]; omega) _ actualSupport
      rw [warmup_one] at warm
      have coined := coin_session sharedTag hmac created credential .serverToBeacon _ 1 chosen warmed.1.2 middle warm
        warmed.2 platform drawn
      exact server_send_session sharedTag hmac created credential _ shape.1 shape.2 (0 + 1) (by omega) middle coined
        platform emitted sent

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach.testPosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach.testPosition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach.OpenedClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach.OpenedClaim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach.reached_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach.reached_session

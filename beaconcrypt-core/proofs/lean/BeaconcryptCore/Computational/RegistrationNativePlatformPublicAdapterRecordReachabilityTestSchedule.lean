-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete
/-! The honest fixture stops its ordinary warm-up immediately before the selected machine position. The original first Test then emits that record with two fixed distinct nonempty messages, retaining the original experiment bit and ledger callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (Valid)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P

/-- Ordinary source sends before the Test emits the target record, with zero warm-up at the first valid position of either role. -/
def warmupCount : Direction → U64 → Nat
  | .beaconToServer, position => position.val - 1
  | .serverToBeacon, position => position.val - 2

/-- Exact source handle of the single honestly completed control session. -/
def testHandle : Direction → PqxdhDeploymentInterface.Handle
  | .beaconToServer => .owner 0
  | .serverToBeacon => .peer 1#u64

/-- Two fixed distinct one-byte source messages retain the original Test selection and satisfy its equal nonzero length rule. -/
def testLeft : Pqxdh.Bytes := [0xff]
def testRight : Pqxdh.Bytes := [0]

/-- The actual first Test admission rule accepts the fixed messages without any callback-success premise. -/
theorem test_messages_admissible : PqxdhDeploymentSecrecy.Admissible testLeft testRight := by
  constructor <;> decide

/-- Every original test bit selects a short nonempty message admitted by the actual source control send. -/
theorem test_message_shape (bit : Bool) :
    (if bit then testRight else testLeft).isEmpty = false ∧
      (if bit then testRight else testLeft).length ≤ 20 := by
  cases bit <;> constructor <;> decide

/-- The post-Finish role offset plus warm-up and the new Test send is the exact selected U64 position, including MAX. -/
theorem warmup_next (direction : Direction) (position : U64) (valid : Valid direction position) :
    (match direction with | .beaconToServer => 0 | .serverToBeacon => 1) +
      warmupCount direction position + 1 = position.val := by
  cases direction with
  | beaconToServer => change 1 ≤ position.val at valid; dsimp only [warmupCount]; omega
  | serverToBeacon => change 2 ≤ position.val at valid; dsimp only [warmupCount]; omega

/-- Original ordinary callbacks warm up only the selected sender, with no test, fresh or read operation. -/
noncomputable def warmup (direction : Direction) (position : U64) :
    OracleComp (Ordinary .P) (Option RawCtxSourceSend.Encrypted) :=
  match direction with
  | .beaconToServer => publicBeaconLoop 0 payload (warmupCount direction position)
  | .serverToBeacon => publicServerLoop 1#u64 payload (warmupCount direction position)

/-- The original public Test takes source slices; the left message is the existing honest fixture payload. -/
def testLeftSlice : Slice U8 := payload

/-- The right public Test alternative is a same-length zero byte slice with its original source representation. -/
def testRightSlice : Slice U8 :=
  ⟨payload.val.map (fun _ => 0#u8), by simpa only [List.length_map] using payload.property⟩

/-- The public source operands retain the exact two native test messages. -/
theorem test_source_bytes :
    TranscriptAuthParts.absSlice testLeftSlice = testLeft ∧
      TranscriptAuthParts.absSlice testRightSlice = testRight := by
  exact ⟨rfl, rfl⟩

/-- The actual original Test query emits the selected record; it does not select an earlier ciphertext from the ledger. -/
noncomputable def test (direction : Direction) : OracleComp Full (Option RawCtxSourceSend.Encrypted) :=
  Full.query (.inr (.test (testHandle direction) testLeftSlice testRightSlice))

/-- Honest registration and Finish, the source-correct warm-up, then exactly one original test on the same session. -/
noncomputable def client (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) :
    OracleComp Full (Option RawCtxSourceSend.Encrypted) := do
  let finished ← simulateQ (modeEmbed .P)
    (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519)
      publication.mldsaPublic publication.serverKeyId)
  match finished with
  | none => pure none
  | some _ => do
      let _ ← simulateQ (modeEmbed .P) (warmup direction position)
      test direction

/-- The publicly implementable high fixture has no reads and preserves the original Test and mode-P ledger. -/
noncomputable def controlAdversary (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P)
      (Option RawCtxSourceSend.Encrypted) :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed .P) (client direction position publication)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmupCount' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmupCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeft

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRight' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRight

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_messages_admissible' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_messages_admissible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_message_shape' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_message_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup_next' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_source_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_source_bytes

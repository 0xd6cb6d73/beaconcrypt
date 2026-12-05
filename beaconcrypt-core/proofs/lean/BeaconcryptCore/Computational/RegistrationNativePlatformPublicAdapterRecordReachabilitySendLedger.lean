-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend
/-! The final ordinary source reply is retained in the original complete public ledger with its actual sending role, public target and fixed payload. This is derived from each actual callback, including its native/platform poststates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom run_bind sends Valid sendCount)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySend (server_query beacon_query)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
private abbrev SendResult (n : Nat) := (((Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) × Native n) × Unit)
variable {n : Nat}

/-- Exact last source command and actual full reply at the ordinary sender. -/
def Recorded (direction : Direction) (result : SendResult n) : Prop :=
  ∃ history, result.1.1.2.transcript = history ++ [match direction with
    | .beaconToServer => ⟨.inl (.inr (.beaconSend 0 (TranscriptAuthParts.absSlice payload))), result.1.1.1⟩
    | .serverToBeacon => ⟨.inl (.inr (.serverSend 1#u64 (TranscriptAuthParts.absSlice payload))), result.1.1.1⟩]

/-- Every nonempty Server loop ends in its actual original complete-ledger callback receipt. -/
theorem server_recorded (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : RegistrationNativeLedger.State) (count : Nat) (positive : 0 < count)
    (before : Native n) (previous : Unit) (result : SendResult n)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger
      (publicServerLoop 1#u64 payload count) before previous)) : Recorded .serverToBeacon result := by
  cases count with
  | zero => omega
  | succ count =>
    change result ∈ support (runFrom sharedTag hmac created owned bounds ledger
      (publicServerLoop 1#u64 payload count >>= fun _ =>
        (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query (.inr (.serverSend 1#u64 payload))) before previous) at supported
    rw [run_bind, mem_support_bind_iff] at supported
    obtain ⟨prior, _earlier, sent⟩ := supported
    unfold runFrom at sent
    rw [simulateQ_spec_query, server_query] at sent
    simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at sent
    obtain ⟨packet, _called, rfl⟩ := sent
    exact ⟨prior.1.1.2.transcript, rfl⟩

/-- Every nonempty Beacon loop retains the original public owner operand and complete-ledger reply. -/
theorem beacon_recorded (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : RegistrationNativeLedger.State) (count : Nat) (positive : 0 < count)
    (before : Native n) (previous : Unit) (result : SendResult n)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger
      (publicBeaconLoop 0 payload count) before previous)) : Recorded .beaconToServer result := by
  cases count with
  | zero => omega
  | succ count =>
    change result ∈ support (runFrom sharedTag hmac created owned bounds ledger
      (publicBeaconLoop 0 payload count >>= fun _ =>
        (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query (.inr (.beaconSend 0 payload))) before previous) at supported
    rw [run_bind, mem_support_bind_iff] at supported
    obtain ⟨prior, _earlier, sent⟩ := supported
    unfold runFrom at sent
    rw [simulateQ_spec_query, beacon_query] at sent
    simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at sent
    obtain ⟨packet, _called, rfl⟩ := sent
    exact ⟨prior.1.1.2.transcript, rfl⟩

/-- Valid ordinary target domains internally guarantee a nonempty final source-send ledger receipt. -/
theorem sends_recorded (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position)
    (ledger : RegistrationNativeLedger.State) (before : Native n) (previous : Unit) (result : SendResult n)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger (sends direction position) before previous)) :
    Recorded direction result := by
  cases direction with
  | beaconToServer =>
    exact beacon_recorded sharedTag hmac created owned bounds ledger position.val valid before previous result supported
  | serverToBeacon =>
    exact server_recorded sharedTag hmac created owned bounds ledger (position.val - 1) (by change 2 ≤ position.val at valid; omega)
      before previous result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.Recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.Recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.server_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.server_recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.beacon_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.beacon_recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.sends_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendLedger.sends_recorded

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend
/-! The actual installed post-Finish source state supports every valid ordinary target. The sender prefix retains its original paired kernels and exact receive fields; the opposite role is framed. Machine bounds, send offsets, nonempty payload and every local lookup are discharged from the actual completed fixture. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom sends sendCount Valid run_typed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (ServerPrefix BeaconPrefix server_loop beacon_loop server_compile beacon_compile)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen (Success)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
private abbrev SendResult (n : Nat) := (((Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) × Native n) × Unit)
variable {n : Nat}

/-- An actual next ordinary reply belongs to the originally paired post-Finish session and the exact selected send-only prefix. -/
def Sent (hmac : HmacSha512) (direction : Direction) (position : U64) (before : Native n) (result : SendResult n) : Prop :=
  ∃ owner server peer shell kernel message,
    before.beacons[0]? = some owner ∧ before.server.world.world.1.server = some server ∧
    server.records.server.peers 1#u64 = some peer ∧
    before.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
    shell.identityKeyId = 1#u64 ∧ kernel.refined.send_chain = peer.kernel.refined.receive_chain ∧
    kernel.refined.receive_chain = peer.kernel.refined.send_chain ∧
    kernel.refined.control.send_sequence = 0#u64 ∧ kernel.refined.control.receive_sequence = 1#u64 ∧
    peer.kernel.refined.control.send_sequence = 1#u64 ∧ peer.kernel.refined.control.receive_sequence = 0#u64 ∧
    result.1.1.1 = some message ∧ message.sequence = position ∧
    match direction with
    | .beaconToServer => BeaconPrefix hmac before owner shell kernel (sendCount direction position) result.1.2 ∧
        message.keyId = shell.control.server_binding.identity_key_id
    | .serverToBeacon => ServerPrefix hmac before 1#u64 peer (sendCount direction position) result.1.2 ∧ message.keyId = 1#u64

/-- Every supported run of the original ordinary frontend from the actual installed Finish state reaches its exact valid target. -/
theorem sends_installed (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position) (created : Created)
    (after : (RustM (Option Pqxdh.Bytes) × Native n) × Unit) (completed : Success after)
    (ledger : RegistrationNativeLedger.State) (result : SendResult n)
    (supported : result ∈ support (runFrom sharedTag hmac created credential bounds ledger (sends direction position) after.1.2 after.2)) :
    Sent hmac direction position after.1.2 result := by
  obtain ⟨application, owner, established, server, peer, shell, kernel, reply, ownerAt, phase, key,
    serverAt, peerAt, kernelAt, shellKey, pairedSend, pairedReceive, beaconSend, beaconReceive, serverSend, serverReceive⟩ := completed
  have actualSupport : (result.1.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.core .P)
          (sends direction position)))).run (after.1.2, after.2)) := by
    rw [← run_typed sharedTag hmac created credential bounds ledger (sends direction position) after.1.2 after.2, support_map]
    exact ⟨result, supported, rfl⟩
  cases direction with
  | serverToBeacon =>
    change 2 ≤ position.val at valid
    simp only [sends, sendCount, server_compile] at actualSupport
    obtain ⟨kept, last⟩ := server_loop sharedTag hmac created credential 1#u64 (TranscriptAuthParts.absSlice payload)
      (by decide) (by decide) after.1.2 server serverAt peer peerAt position (position.val - 1)
      (by rw [serverSend]; change 1 + (position.val - 1) ≤ position.val; omega) _ actualSupport
    obtain countZero | ⟨message, returned, targetId, sequence⟩ := last
    · omega
    · refine ⟨owner, server, peer, shell, kernel, message, ownerAt, serverAt, peerAt, kernelAt,
        shellKey, pairedSend, pairedReceive, beaconSend, beaconReceive, serverSend, serverReceive, returned, ?_, kept, targetId⟩
      apply UScalar.eq_of_val_eq
      rw [sequence, serverSend]
      change 1 + (position.val - 1) = position.val
      omega
  | beaconToServer =>
    change 1 ≤ position.val at valid
    simp only [sends, sendCount, beacon_compile] at actualSupport
    obtain ⟨kept, last⟩ := beacon_loop sharedTag hmac created credential (TranscriptAuthParts.absSlice payload)
      (by decide) (by decide) 0 after.1.2 owner ownerAt shell kernel kernelAt position position.val
      (by rw [beaconSend]; change 0 + position.val ≤ position.val; omega) _ actualSupport
    obtain countZero | ⟨message, current, returned, installed, targetId, sameSequence, sequence⟩ := last
    · omega
    · refine ⟨owner, server, peer, shell, kernel, message, ownerAt, serverAt, peerAt, kernelAt,
        shellKey, pairedSend, pairedReceive, beaconSend, beaconReceive, serverSend, serverReceive, returned, ?_, kept, targetId⟩
      apply UScalar.eq_of_val_eq
      rw [sequence, beaconSend]
      change 0 + position.val = position.val
      omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach.Sent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach.Sent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach.sends_installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendReach.sends_installed

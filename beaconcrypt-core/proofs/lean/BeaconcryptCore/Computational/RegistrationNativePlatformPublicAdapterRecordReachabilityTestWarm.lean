-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
/-! The actual warm-up prefix stops at the predecessor of the selected test record. Zero-length prefixes retain their exact post-Finish kernels, and representable U64 targets supply the final Test send's counter availability, including MAX. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom run_typed Valid)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (ServerPrefix BeaconPrefix server_loop beacon_loop server_compile beacon_compile)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen (Success)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (warmupCount warmup warmup_next)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux (Prefix prefix_available)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
private abbrev Result (n : Nat) := (((Option RawCtxSourceSend.Encrypted × RegistrationNativeLedger.State) × Native n) × Unit)
variable {n : Nat}

/-- The same originally paired source session is retained after exactly the approved ordinary warm-up sends. -/
def Warm (hmac : HmacSha512) (direction : Direction) (position : U64) (before : Native n) (result : Result n) : Prop :=
  ∃ owner server peer shell kernel,
    before.beacons[0]? = some owner ∧ before.server.world.world.1.server = some server ∧
    server.records.server.peers 1#u64 = some peer ∧
    before.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
    shell.identityKeyId = 1#u64 ∧ kernel.refined.send_chain = peer.kernel.refined.receive_chain ∧
    kernel.refined.receive_chain = peer.kernel.refined.send_chain ∧
    kernel.refined.control.send_sequence = 0#u64 ∧ kernel.refined.control.receive_sequence = 1#u64 ∧
    peer.kernel.refined.control.send_sequence = 1#u64 ∧ peer.kernel.refined.control.receive_sequence = 0#u64 ∧
    match direction with
    | .beaconToServer => BeaconPrefix hmac before owner shell kernel (warmupCount direction position) result.1.2
    | .serverToBeacon => ServerPrefix hmac before 1#u64 peer (warmupCount direction position) result.1.2

/-- Every supported original warm-up run from the actual completed Finish state retains the exact predecessor prefix; the base cases use accepted prefix_zero. -/
theorem warmup_installed (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (valid : Valid direction position) (created : Created)
    (after : (RustM (Option Pqxdh.Bytes) × Native n) × Unit) (completed : Success after)
    (ledger : RegistrationNativeLedger.State) (result : Result n)
    (supported : result ∈ support (runFrom sharedTag hmac created credential bounds ledger (warmup direction position) after.1.2 after.2)) :
    Warm hmac direction position after.1.2 result := by
  obtain ⟨application, owner, established, server, peer, shell, kernel, reply, ownerAt, phase, key,
    serverAt, peerAt, kernelAt, shellKey, pairedSend, pairedReceive, beaconSend, beaconReceive, serverSend, serverReceive⟩ := completed
  have actualSupport : (result.1.1.1, (result.1.2, result.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.core .P)
          (warmup direction position)))).run (after.1.2, after.2)) := by
    rw [← run_typed sharedTag hmac created credential bounds ledger (warmup direction position) after.1.2 after.2, support_map]
    exact ⟨result, supported, rfl⟩
  cases direction with
  | serverToBeacon =>
      change 2 ≤ position.val at valid
      simp only [warmup, warmupCount, server_compile] at actualSupport
      have kept := (server_loop sharedTag hmac created credential 1#u64 (TranscriptAuthParts.absSlice payload)
        (by decide) (by decide) after.1.2 server serverAt peer peerAt position (position.val - 2)
        (by rw [serverSend]; change 1 + (position.val - 2) ≤ position.val; omega) _ actualSupport).1
      exact ⟨owner, server, peer, shell, kernel, ownerAt, serverAt, peerAt, kernelAt, shellKey,
        pairedSend, pairedReceive, beaconSend, beaconReceive, serverSend, serverReceive, kept⟩
  | beaconToServer =>
      change 1 ≤ position.val at valid
      simp only [warmup, warmupCount, beacon_compile] at actualSupport
      have kept := (beacon_loop sharedTag hmac created credential (TranscriptAuthParts.absSlice payload)
        (by decide) (by decide) 0 after.1.2 owner ownerAt shell kernel kernelAt position (position.val - 1)
        (by rw [beaconSend]; change 0 + (position.val - 1) ≤ position.val; omega) _ actualSupport).1
      exact ⟨owner, server, peer, shell, kernel, ownerAt, serverAt, peerAt, kernelAt, shellKey,
        pairedSend, pairedReceive, beaconSend, beaconReceive, serverSend, serverReceive, kept⟩

/-- The selected sender remains strictly before the representable test target, so its actual source counter is available even for target MAX. -/
theorem warmup_available (hmac : HmacSha512) (direction : Direction) (position : U64)
    (valid : Valid direction position) (initial current : ConcreteRatchetKernel)
    (offset : initial.refined.control.send_sequence.val = match direction with | .beaconToServer => 0 | .serverToBeacon => 1)
    (kept : Prefix hmac initial current (warmupCount direction position)) :
    current.refined.control.send_sequence ≠ core.num.U64.MAX ∧
      current.refined.control.send_sequence.val + 1 = position.val := by
  have next : initial.refined.control.send_sequence.val + warmupCount direction position + 1 = position.val := by
    cases direction with
    | beaconToServer =>
        change initial.refined.control.send_sequence.val = 0 at offset
        rw [offset]
        exact warmup_next .beaconToServer position valid
    | serverToBeacon =>
        change initial.refined.control.send_sequence.val = 1 at offset
        rw [offset]
        exact warmup_next .serverToBeacon position valid
  refine ⟨prefix_available hmac initial current _ position kept (by omega), ?_⟩
  rw [kept.1]
  exact next

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm.Warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm.Warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm.warmup_installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm.warmup_installed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm.warmup_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm.warmup_available

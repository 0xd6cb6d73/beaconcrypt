-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The actual original Test sends on the warmed honest session and reaches the exact target U64 record. Direction-specific source receipts retain the installed kernel, key ID and chain progress. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission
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


open RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady (Ready)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (test_message_shape)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySend (server_native_step beacon_native_step)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux (Progress)
private abbrev SendResult (n : Nat) := (Option RawCtxSourceSend.Encrypted × Native n) × Unit

/-- The exact newly emitted source record and installed kernel on its original selected handle, preserving direction-specific key IDs. -/
def Emitted (hmac : HmacSha512) (direction : Direction) (position : U64) (before : Native n) (result : SendResult n) : Prop :=
  ∃ message, result.1.1 = some message ∧ message.sequence = position ∧ result.1.2.pool = before.pool ∧
    match direction with
    | .beaconToServer => ∃ owner shell kernel current,
        before.beacons[0]? = some owner ∧
        before.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
        result.1.2.server.world.world.1.owners[owner.worldOwner]? = some (.established shell current) ∧
        message.keyId = shell.control.server_binding.identity_key_id ∧ Progress hmac kernel current message
    | .serverToBeacon => ∃ server peer currentServer currentPeer,
        before.server.world.world.1.server = some server ∧ server.records.server.peers 1#u64 = some peer ∧
        result.1.2.server.world.world.1.server = some currentServer ∧ currentServer.records.server.peers 1#u64 = some currentPeer ∧
        message.keyId = 1#u64 ∧ Progress hmac peer.kernel currentPeer.kernel message

/-- Each original Test bit reaches exactly the selected representable U64 sequence through the actual typed sender callback. -/
theorem native_test_send (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (direction : Direction) (position : U64)
    (before : Native n) (ready : Ready direction position before) (bit : Bool) (previous : Unit)
    (result : SendResult n)
    (supported : result ∈ support (match direction with
      | .serverToBeacon => ((implementation sharedTag hmac created owned
          (.inr (.serverSend 1#u64 (if bit then testRight else testLeft)))).run before).run previous
      | .beaconToServer => ((implementation sharedTag hmac created owned
          (.inr (.beaconSend 0 (if bit then testRight else testLeft)))).run before).run previous)) :
    Emitted hmac direction position before result := by
  have shape := test_message_shape bit
  cases direction with
  | beaconToServer =>
      obtain ⟨owner, shell, kernel, ownerAt, kernelAt, available, nextAt⟩ := ready
      obtain ⟨message, current, returned, installed, key, progress, _beacons, pool, _server⟩ :=
        beacon_native_step sharedTag hmac created owned _ shape.1 shape.2 0 before owner ownerAt shell kernel kernelAt
          available previous result supported
      exact ⟨message, returned, UScalar.eq_of_val_eq (progress.1.trans nextAt), pool,
        owner, shell, kernel, current, ownerAt, kernelAt, installed, key, progress⟩
  | serverToBeacon =>
      obtain ⟨server, peer, serverAt, peerAt, available, nextAt⟩ := ready
      obtain ⟨message, currentServer, currentPeer, returned, installed, found, key, progress,
        _identity, _metadata, _beacons, pool, _owners⟩ :=
        server_native_step sharedTag hmac created owned _ shape.1 shape.2 1#u64 before server serverAt peer peerAt
          available previous result supported
      exact ⟨message, returned, UScalar.eq_of_val_eq (progress.1.trans nextAt), pool,
        server, peer, currentServer, currentPeer, serverAt, peerAt, installed, found, key, progress⟩

/-- The actual supported original first Test retains its sampled bit, exact post-coin state, successful source target and single full ledger receipt, with original transcript admission. -/
theorem test_emits (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (ledger : Ledger)
    (clean : RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.Clean ledger)
    (before : Native n) (ready : Ready direction position before) (previous : Unit)
    (result : (((Option RawCtxSourceSend.Encrypted × Ledger) × Native n) × Unit))
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger (test direction) before previous)) :
    ∃ (chosen : Fin 2) (middle : Native n) (platform : Unit) (emitted : SendResult n),
      ((chosen, middle), platform) ∈ support (((implementation sharedTag hmac created owned (.inl 1)).run before).run previous) ∧
      result = (((emitted.1.1, RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.testLedger ledger direction
        (decide (chosen = 1)) emitted.1.1), emitted.1.2), emitted.2) ∧
      Emitted hmac direction position middle emitted ∧
      PqxdhRecordLiftIdeal.AdmittedTest (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
        created.server.server.metadata.sender ledger.ledger.transcript (testHandle direction) testLeft testRight := by
  cases direction with
  | beaconToServer =>
      rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.run_test sharedTag hmac created owned bounds ledger clean.1 .beaconToServer before previous] at supported
      simp only [mem_support_bind_iff] at supported
      obtain ⟨⟨⟨chosen, middle⟩, platform⟩, drawn, following⟩ := supported
      simp only [mem_support_pure_iff] at following
      obtain ⟨emitted, sent, returned⟩ := following
      have kept := RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.coin_ready
        sharedTag hmac created owned .beaconToServer position before middle ready chosen previous platform drawn
      exact ⟨chosen, middle, platform, emitted, drawn, returned,
        native_test_send sharedTag hmac created owned .beaconToServer position middle kept (decide (chosen = 1)) platform emitted sent,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.first_test_admitted
          _ _ _ ledger clean (testHandle .beaconToServer) testLeft testRight
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_messages_admissible⟩
  | serverToBeacon =>
      rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.run_test sharedTag hmac created owned bounds ledger clean.1 .serverToBeacon before previous] at supported
      simp only [mem_support_bind_iff] at supported
      obtain ⟨⟨⟨chosen, middle⟩, platform⟩, drawn, following⟩ := supported
      simp only [mem_support_pure_iff] at following
      obtain ⟨emitted, sent, returned⟩ := following
      have kept := RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.coin_ready
        sharedTag hmac created owned .serverToBeacon position before middle ready chosen previous platform drawn
      exact ⟨chosen, middle, platform, emitted, drawn, returned,
        native_test_send sharedTag hmac created owned .serverToBeacon position middle kept (decide (chosen = 1)) platform emitted sent,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.first_test_admitted
          _ _ _ ledger clean (testHandle .serverToBeacon) testLeft testRight
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test_messages_admissible⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission.Emitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission.Emitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission.native_test_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission.native_test_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission.test_emits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission.test_emits

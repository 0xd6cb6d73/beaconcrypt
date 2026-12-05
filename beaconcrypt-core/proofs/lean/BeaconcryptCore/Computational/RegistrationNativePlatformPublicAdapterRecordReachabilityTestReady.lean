-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The approved warm-up and actual Test coin retain a source sender immediately before the requested U64 position, including MAX. No caller supplies counter availability to the whole fixture. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady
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


open ratchet ratchet.concrete
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestWarm (Warm warmup_available)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (Valid)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin (coin_frame)

/-- Exact selected source sender and its next representable record before the one Test. -/
def Ready (direction : Direction) (position : U64) (state : Native n) : Prop :=
  match direction with
  | .beaconToServer => ∃ owner shell kernel,
      state.beacons[0]? = some owner ∧
      state.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
      kernel.refined.control.send_sequence ≠ core.num.U64.MAX ∧
      kernel.refined.control.send_sequence.val + 1 = position.val
  | .serverToBeacon => ∃ server peer,
      state.server.world.world.1.server = some server ∧
      server.records.server.peers 1#u64 = some peer ∧
      peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX ∧
      peer.kernel.refined.control.send_sequence.val + 1 = position.val

/-- Actual warm-up prefixes derive source sender availability and the exact Test sequence internally, including zero warm-up. -/
theorem warm_ready (hmac : HmacSha512) (direction : Direction) (position : U64)
    (valid : Valid direction position) (initial : Native n)
    (result : (((Option RawCtxSourceSend.Encrypted × Ledger) × Native n) × Unit))
    (warm : Warm hmac direction position initial result) : Ready direction position result.1.2 := by
  obtain ⟨owner, server, peer, shell, kernel, ownerAt, serverAt, peerAt, kernelAt, _key,
    _pairS, _pairR, beaconSend, _beaconReceive, serverSend, _serverReceive, kept⟩ := warm
  cases direction with
  | beaconToServer =>
      obtain ⟨current, installed, keptPrefix, owners, _pool, _server⟩ := kept
      have next := warmup_available hmac .beaconToServer position valid kernel current (congrArg UScalar.val beaconSend) keptPrefix
      exact ⟨owner, shell, current, by rw [owners]; exact ownerAt, installed, next⟩
  | serverToBeacon =>
      obtain ⟨currentServer, current, installed, found, keptPrefix, _identity, _metadata, _owners, _pool, _worldOwners⟩ := kept
      have next := warmup_available hmac .serverToBeacon position valid peer.kernel current.kernel (congrArg UScalar.val serverSend) keptPrefix
      exact ⟨currentServer, current, installed, found, next⟩

/-- Every actually sampled original Test coin preserves the selected sender, while retaining its actual changed primitive counters. -/
theorem coin_ready (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (direction : Direction) (position : U64)
    (before after : Native n) (ready : Ready direction position before) (chosen : Fin 2) (previous next : Unit)
    (supported : ((chosen, after), next) ∈ support
      (((implementation sharedTag hmac created owned (.inl 1)).run before).run previous)) :
    Ready direction position after := by
  obtain ⟨counts, rfl⟩ := coin_frame sharedTag hmac created owned 1 chosen before after previous next supported
  cases direction with
  | beaconToServer =>
      obtain ⟨owner, shell, kernel, ownerAt, kernelAt, available, nextAt⟩ := ready
      exact ⟨owner, shell, kernel, ownerAt, kernelAt, available, nextAt⟩
  | serverToBeacon =>
      obtain ⟨server, peer, serverAt, peerAt, available, nextAt⟩ := ready
      exact ⟨server, peer, serverAt, peerAt, available, nextAt⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.Ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.Ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.warm_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.warm_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.coin_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady.coin_ready

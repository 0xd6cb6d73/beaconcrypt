-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission
/-! The sender's kernel across the single Test of the control at the native level (S6 of the live forward-secrecy non-vacuity controls). The Test's coin changes only the primitive counters, so every record owner's native kernel is unchanged by it. From a ready warm-up state, every supported actual Test (coin, then one typed send of the tested sender) ends with the sender's native kernel one functional KDF step further along its send chain, at the next send counter, for the Beacon-to-Server direction (Beacon owner 0, whose roster entry the send keeps) and the Server-to-Beacon direction (Server peer 1). Statements hold for every HMAC and every shared tag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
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
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup


private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestReady (Ready)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySend (server_native_step beacon_native_step)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (test_message_shape test testLeft testRight)

/-- The Test's coin changes only the primitive counters, so it keeps every record owner's native kernel. -/
theorem coin_kernel (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (before : Native n)
    (counts : PqxdhRecordLiftWorld.Counts) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before
      {before.server.world.world.1 with primitive := (counts, before.server.world.world.1.primitive.2)}) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner before := by
  cases owner <;> rfl

/-- One supported actual Test from a ready warm-up state advances the tested sender's native kernel by exactly one functional KDF step along its send chain and one send counter. -/
theorem test_kernel (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (position : U64) (ledger : Ledger) (fresh : ledger.ledger.test = none)
    (before : Native n) (ready : Ready d position before) (previous : Unit)
    (result : ((Option RawCtxSourceSend.Encrypted × Ledger) × Native n) × Unit)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.runFrom sharedTag hmac created
      owned bounds ledger (test d) before previous)) :
    ∃ warm final, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender d) before = some warm ∧ RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender d) result.1.2 = some final ∧
      final.refined.send_chain = (ratchet.concrete.interpretedStep (RawCtxSourceHkdf.response (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac).source.crypto) warm.refined.send_chain).chain ∧
      final.refined.control.send_sequence.val = warm.refined.control.send_sequence.val + 1 := by
  cases d <;>
    rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall.run_test sharedTag hmac created owned bounds ledger fresh _
      before previous] at supported <;>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported <;>
    obtain ⟨⟨⟨chosen, middle⟩, platform⟩, drawn, emitted, sent, rfl⟩ := supported <;>
    obtain ⟨counts, rfl⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestCoin.coin_frame sharedTag hmac created owned 1
      chosen before _ previous platform drawn
  case beaconToServer =>
    have shape := test_message_shape (decide (chosen = 1))
    obtain ⟨owner, shell, kernel, ownerAt, kernelAt, available, _⟩ := ready
    obtain ⟨message, current, _, installed, _, progress, beacons, _, _⟩ :=
      beacon_native_step sharedTag hmac created owned _ shape.1 shape.2 0
        (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before
        {before.server.world.world.1 with primitive := (counts, before.server.world.world.1.primitive.2)}) owner ownerAt shell kernel kernelAt
        available platform emitted sent
    refine ⟨kernel, current, ?_, ?_, progress.2.2.1, ?_⟩
    · simp [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, ownerAt, kernelAt, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel]
    · show (emitted.1.2.beacons[0]?).bind (fun beacon =>
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel
          emitted.1.2.server.world.world.1.owners[beacon.worldOwner]?) = some current
      rw [beacons]
      change (before.beacons[0]?).bind (fun beacon =>
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel
          emitted.1.2.server.world.world.1.owners[beacon.worldOwner]?) = some current
      rw [ownerAt, Option.bind_some, installed]
      rfl
    · rw [progress.2.1, progress.1]
  case serverToBeacon =>
    have shape := test_message_shape (decide (chosen = 1))
    obtain ⟨server, peer, serverAt, peerAt, available, _⟩ := ready
    obtain ⟨message, currentServer, currentPeer, _, installed, found, _, progress, _⟩ :=
      server_native_step sharedTag hmac created owned _ shape.1 shape.2 1#u64
        (RegistrationNativePlatformOrdinaryExperiment.replaceWorld before
        {before.server.world.world.1 with primitive := (counts, before.server.world.world.1.primitive.2)}) server serverAt peer peerAt
        available platform emitted sent
    refine ⟨peer.kernel, currentPeer.kernel, ?_, ?_, progress.2.2.1, ?_⟩
    · simp [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, serverAt, peerAt]
    · simp [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.sender, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, installed, found]
    · rw [progress.2.1, progress.1]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest.coin_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest.coin_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest.test_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesTest.test_kernel

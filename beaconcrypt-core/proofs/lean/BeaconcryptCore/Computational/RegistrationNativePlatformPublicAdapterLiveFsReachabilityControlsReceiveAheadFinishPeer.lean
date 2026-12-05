-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel
/-! The Server peer of the registered session after the actual typed Finish of the honest fixture. The Beacon Finish callback runs only Beacon-side work: on every supported outcome the Server's record store is exactly the one the actual Build installed. Its peer `1` is the peer recorded by the Build receipt, whose kernel is the source-derived Server seed kernel. That kernel is built by the counter constructor, so it is structurally valid with an empty skipped-key cache. This holds for every shared KEM tag, HMAC and fresh bounds of the control and adds no premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishPeer
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt (BuildReceipt build_receipt)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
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
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control

/-- On every supported actual Finish of the fixture, the Server keeps the Build-installed record store, and its peer `1` is structurally valid with an empty skipped-key cache. -/
theorem finish_peer (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (reached : ((Option Response × Ledger) × Native) × Unit)
    (prefixSupported : some (created, reached) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds))
    (response : Response) (responseReply : reached.1.1.1 = some response)
    (after : (RustM (Option Pqxdh.Bytes) × Native) × Unit)
    (supported : after ∈ support (((implementation sharedTag hmac created credential
      (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized)))).run reached.1.2).run reached.2)) :
    ∃ server peer, after.1.2.server.world.world.1.server = some server ∧ server.records.server.peers 1#u64 = some peer ∧
      ratchet.refined.ValidRefined peer.kernel.refined ∧ peer.kernel.refined.control.receive_cache.len.val = 0 := by
  obtain ⟨receipt⟩ := build_receipt sharedTag hmac bounds created reached prefixSupported
  have responseEq : response = ⟨receipt.encoded, 1#u64⟩ := Option.some.inj (responseReply.symm.trans receipt.reply)
  subst response
  rw [receipt.decoded] at supported
  change after ∈ support (((RegistrationNativePlatformExperiment.liftNative
      (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit))
      (RegistrationNativeExperiment.beacon (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (RegistrationNativePlatformBeaconFinish.finish (taggedSetup sharedTag hmac) control wire 0
          (some (RegistrationNativeWire.responsePacket receipt.response))))).run reached.1.2).run reached.2) at supported
  have nativeSupported := RegistrationNativePlatformHashReceipt.native_support
    (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)) _ after.1 reached.2 after.2 supported
  rw [RegistrationNativeFinishLifetime.complete (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
    wire 0 receipt.owner receipt.pending receipt.oneTime (some (RegistrationNativeWire.responsePacket receipt.response))
    reached.1.2 receipt.found receipt.phase receipt.ready, support_map] at nativeSupported
  obtain ⟨bodyResult, bodyCalled, postEq⟩ := nativeSupported
  have afterNative := (congrArg Prod.snd postEq).symm
  have frame := RegistrationNativePlatformSdkServerFrame.finish_after 0 receipt.owner
    (RegistrationResponse.abortedState receipt.pending) bodyResult.1.1 reached.1.2.beacons bodyResult.1.2 bodyResult.2
  have bodyFrame := RegistrationNativePlatformSdkServerFrame.finish_tree (taggedSetup sharedTag hmac) checks
    (taggedRepresentation sharedTag hmac) created wire receipt.pending (some (RegistrationNativeWire.responsePacket receipt.response))
    receipt.owner receipt.oneTime reached.1.2 bodyResult bodyCalled
  have serverSame := congrArg RegistrationNativePlatformSdkServerFrame.ServerImage.records (frame.trans bodyFrame)
  have serverFound : after.1.2.server.world.world.1.server = some receipt.server := by
    rw [afterNative]
    exact serverSame.trans receipt.installed
  have kernelEq := receipt.kernel.trans
    (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.server_kernel sharedTag hmac created reached receipt)
  have valid := RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishKernel.kernel_valid .server
    (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
      (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1,
      (PqxdhServerAuthKeySchedule.fromRoot (taggedSetup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).2)
  rw [← kernelEq] at valid
  exact ⟨receipt.server, receipt.peer, serverFound, receipt.peerFound, valid⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishPeer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishPeer.finish_peer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishPeer.finish_peer

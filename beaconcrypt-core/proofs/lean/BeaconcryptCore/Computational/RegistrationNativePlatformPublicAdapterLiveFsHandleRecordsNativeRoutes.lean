-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsNativeCalls
/-! Actual owner, Beacon phase and stored-AD Server routing execute the same interpreted direction-indexed controllers, keeping complete owner state and both dynamic backend layers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (backend)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)

theorem owner_native {Metadata : Type} (senderId : U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : RawCtxChainOwner.State KernelH Metadata) :
    simulateQ (backend setup codec reserve)
      ((RawCtxMixedOwner.ownerImpl senderId decode query).run
        (RawCtxChainOwner.nativeState (renderKernel setup.source root) before)) =
      Prod.map id (RawCtxChainOwner.nativeState (renderKernel setup.source root)) <$>
        (RawCtxChainOwner.ownerImpl (callsH (productionCell setup.source root) (backend setup codec reserve))
          senderId decode query).run before := by
  apply RawCtxChainOwner.owner_native
  · exact receive_native setup codec reserve root
  · exact send_native setup codec reserve root

theorem beacon_native (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State KernelH) :
    simulateQ (backend setup codec reserve)
      ((PqxdhRecordLiftBeacon.handler decode query).run
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (renderKernel setup.source root) before)) =
      Prod.map id (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (renderKernel setup.source root)) <$>
        (beaconRecordH (productionCell setup.source root) (backend setup codec reserve) decode query).run before :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler_native (renderKernel setup.source root)
    (backend setup codec reserve)
    (RawCtxChainOwner.ownerImpl (callsH (productionCell setup.source root) (backend setup codec reserve)))
    (owner_native setup codec reserve root) decode query before

theorem server_native {Metadata PeerMetadata : Type} (associatedData : PeerMetadata → Pqxdh.Bytes)
    (sender : Metadata → U64) (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata) :
    simulateQ (backend setup codec reserve)
      ((MldsaServerRouting.handler associatedData sender route decode query).run
        (RawCtxGenericRoleStorage.nativeServer (renderKernel setup.source root) before)) =
      Prod.map id (RawCtxGenericRoleStorage.nativeServer (renderKernel setup.source root)) <$>
        (serverRecordH (productionCell setup.source root) (backend setup codec reserve)
          associatedData sender route decode query).run before :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler_native (renderKernel setup.source root)
    (backend setup codec reserve)
    (RawCtxChainOwner.ownerImpl (callsH (productionCell setup.source root) (backend setup codec reserve)))
    (owner_native setup codec reserve root) associatedData sender route decode query before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.owner_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.owner_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.beacon_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.beacon_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.server_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.server_native

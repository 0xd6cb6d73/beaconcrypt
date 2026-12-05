-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsNativeRoutes
/-! Actual native frame journals keep failed-writer frames, reached primitive state and full platform effects under the directional owner and routing source laws. -/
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

/-- The actual logged Beacon callback uses the production interpretation of the root-free cell-parametric handler. -/
theorem beacon_frame_source (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State KernelH)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read query).run
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (renderKernel setup.source root) before)))).run primitive).run previous =
      (fun result => (((result.1.1.1, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (renderKernel setup.source root) result.1.1.2),
        result.1.2), result.2)) <$>
        (((beaconRecordH (productionCell setup.source root) (backend setup codec reserve) read query).run before).run primitive).run (previous, []) := by
  have framed := RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source setup codec reserve
    ((PqxdhRecordLiftBeacon.handler read query).run
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (renderKernel setup.source root) before)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun work => ((work.run primitive).run (previous, [])))
    (beacon_native setup codec reserve root read query before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using joint

/-- The actual logged stored-AD Server callback uses the same cell-parametric owner operation. -/
theorem server_frame_source {Metadata PeerMetadata : Type} (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler associated sender route read query).run
          (RawCtxGenericRoleStorage.nativeServer (renderKernel setup.source root) before)))).run primitive).run previous =
      (fun result => (((result.1.1.1, RawCtxGenericRoleStorage.nativeServer (renderKernel setup.source root) result.1.1.2),
        result.1.2), result.2)) <$>
        (((serverRecordH (productionCell setup.source root) (backend setup codec reserve) associated sender route read query).run before).run primitive).run (previous, []) := by
  have framed := RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source setup codec reserve
    ((MldsaServerRouting.handler associated sender route read query).run
      (RawCtxGenericRoleStorage.nativeServer (renderKernel setup.source root) before)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun work => ((work.run primitive).run (previous, [])))
    (server_native setup codec reserve root associated sender route read query before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using joint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.beacon_frame_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.beacon_frame_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.server_frame_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.server_frame_source

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Exact source frame journals for the cell-parametric Beacon and stored-AD Server callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Kernel nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic (productionCells)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam (beacon server)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (backend)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput)

/-- The actual logged Beacon callback uses the production interpretation of the root-free cell-parametric handler. -/
theorem beacon_source (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State Kernel)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read query).run
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (nativeKernel setup.source start []) before)))).run primitive).run previous =
      (fun result => (((result.1.1.1, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (nativeKernel setup.source start []) result.1.1.2),
        result.1.2), result.2)) <$>
        (((beacon (productionCells setup.source start) (backend setup codec reserve) read query).run before).run primitive).run (previous, []) := by
  have framed := RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source setup codec reserve
    ((PqxdhRecordLiftBeacon.handler read query).run
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (nativeKernel setup.source start []) before)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun work => ((work.run primitive).run (previous, [])))
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon_production setup codec reserve start read query before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using joint

/-- The actual logged stored-AD Server callback uses the same cell-parametric owner operation. -/
theorem server_source {Metadata PeerMetadata : Type} (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RawCtxGenericRoleStorage.ServerState Kernel Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler associated sender route read query).run
          (RawCtxGenericRoleStorage.nativeServer (nativeKernel setup.source start []) before)))).run primitive).run previous =
      (fun result => (((result.1.1.1, RawCtxGenericRoleStorage.nativeServer (nativeKernel setup.source start []) result.1.1.2),
        result.1.2), result.2)) <$>
        (((server (productionCells setup.source start) (backend setup codec reserve) associated sender route read query).run before).run primitive).run (previous, []) := by
  have framed := RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source setup codec reserve
    ((MldsaServerRouting.handler associated sender route read query).run
      (RawCtxGenericRoleStorage.nativeServer (nativeKernel setup.source start []) before)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun work => ((work.run primitive).run (previous, [])))
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server_production setup codec reserve start associated sender route read query before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using joint
#guard_full_output_values beacon_source includes [RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon_production]
#guard_full_output_values server_source includes [RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server_production]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelFrame.server_source

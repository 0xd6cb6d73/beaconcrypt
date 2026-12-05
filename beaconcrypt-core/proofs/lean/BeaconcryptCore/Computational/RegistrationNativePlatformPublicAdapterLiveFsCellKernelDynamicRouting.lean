-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual Beacon and stored-AD Server callbacks under production opaque-cell interpretation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Kernel nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls (calls owner)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (backend)
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : RootOutput)

/-- Every actual Beacon phase and record reply retains its source state and dynamic frame journal. -/
theorem beacon (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State Kernel) :
    simulateQ (backend setup codec reserve)
      ((PqxdhRecordLiftBeacon.handler decode query).run
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (nativeKernel setup.source start []) before)) =
      Prod.map id (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native (nativeKernel setup.source start [])) <$>
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
          (RawCtxChainOwner.ownerImpl (calls setup codec reserve start)) decode query).run before :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler_native (nativeKernel setup.source start [])
    (backend setup codec reserve) (RawCtxChainOwner.ownerImpl (calls setup codec reserve start))
    (owner setup codec reserve start) decode query before

/-- Every actual stored-AD Server route retains the peer map and dynamic platform/frame state. -/
theorem server {Metadata PeerMetadata : Type} (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : RawCtxGenericRoleStorage.ServerState Kernel Metadata PeerMetadata) :
    simulateQ (backend setup codec reserve)
      ((MldsaServerRouting.handler associatedData sender route decode query).run
        (RawCtxGenericRoleStorage.nativeServer (nativeKernel setup.source start []) before)) =
      Prod.map id (RawCtxGenericRoleStorage.nativeServer (nativeKernel setup.source start [])) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
          (RawCtxChainOwner.ownerImpl (calls setup codec reserve start)) associatedData sender route decode query).run before :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler_native (nativeKernel setup.source start [])
    (backend setup codec reserve) (RawCtxChainOwner.ownerImpl (calls setup codec reserve start))
    (owner setup codec reserve start) associatedData sender route decode query before
#guard_full_output_values beacon includes [RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler_native, owner]
#guard_full_output_values server includes [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler_native, owner]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.server

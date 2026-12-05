-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! World-independent dynamic callbacks are parameterized by one cell service and the original native primitive backend. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle Kernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep (step)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable (cell : QueryImpl CellSpec m) (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))

/-- Each opaque cell invocation has the same one-call source primitive charge. -/
noncomputable def derive (handle : Handle) : StateT PqxdhRecordLiftWorld.Primitive m (Handle × RatchetMaterial) := fun before =>
  (fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)) <$> simulateQ cell (step handle)

noncomputable def receiveLabels :
    QueryImpl (RawCtxChainReceive.ReceiveSpec Handle Handle RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl handle => derive cell handle
  | .inr pending => receiveNative backend (.inr (RawCtxInterpretedOpening.toNative
      (RawCtxChainInterpretation.mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

noncomputable def sendLabels :
    QueryImpl (RawCtxChainSend.SendSpec Handle Handle RatchetMaterial RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl handle => derive cell handle
  | .inr pending => sendNative backend (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

noncomputable def calls : RawCtxChainOwner.Calls Kernel (StateT PqxdhRecordLiftWorld.Primitive m) :=
  { receive := fun entry requested context => simulateQ (receiveLabels cell backend) (RawCtxChainReceive.execute entry requested context)
    send := fun entry context => simulateQ (sendLabels cell backend) (RawCtxChainSend.execute entry context) }

/-- The actual production callback is this same cell-parametric code, interpreted at world zero. -/
theorem calls_production {I KemSK P E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput) :
    calls (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicCalls.calls setup codec reserve start := rfl

/-- The cell-parametric Beacon handler receives no source root, lineage chain or interpretation function. -/
noncomputable def beacon (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxMixedOwner.SourceSpec (StateT (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State Kernel)
      (StateT PqxdhRecordLiftWorld.Primitive m)) :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler (RawCtxChainOwner.ownerImpl (calls cell backend)) decode

/-- The cell-parametric Server handler keeps stored peer metadata and the actual routing logic. -/
noncomputable def server {Metadata PeerMetadata : Type} (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxServerMixed.SourceSpec (StateT (RawCtxGenericRoleStorage.ServerState Kernel Metadata PeerMetadata)
      (StateT PqxdhRecordLiftWorld.Primitive m)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
    (RawCtxChainOwner.ownerImpl (calls cell backend)) associatedData sender route decode

/-- The actual complete Beacon callback is the production interpretation of this cell-parametric handler. -/
theorem beacon_production {I KemSK P E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State Kernel) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
      ((PqxdhRecordLiftBeacon.handler decode query).run
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel setup.source start []) before)) =
      Prod.map id (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel setup.source start [])) <$>
        (beacon (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) decode query).run before :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.beacon setup codec reserve start decode query before

/-- The actual stored-AD Server callback is the same production interpretation. -/
theorem server_production {I KemSK P E Reader Response Metadata PeerMetadata : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RawCtxGenericRoleStorage.ServerState Kernel Metadata PeerMetadata) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
      ((MldsaServerRouting.handler associatedData sender route decode query).run
        (RawCtxGenericRoleStorage.nativeServer (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel setup.source start []) before)) =
      Prod.map id (RawCtxGenericRoleStorage.nativeServer (RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel setup.source start [])) <$>
        (server (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) associatedData sender route decode query).run before :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.server setup codec reserve start associatedData sender route decode query before

#guard_full_output_values derive includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step,
  RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive]
#guard_full_output_values beacon_production includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.beacon]
#guard_full_output_values server_production includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicRouting.server]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.derive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.receiveLabels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.sendLabels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server_production

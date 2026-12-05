-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam
/-! The original generic record controllers run on direction-indexed opaque chains and preserve the complete World, platform state and produced-frame journal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
/-! The generic receive/send controllers and native primitive callbacks use the direction-indexed ChainH. -/
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic (receiveNative sendNative)
section Records
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable (cell : QueryImpl (CellService.Spec + unifSpec) m)
variable (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive m))

noncomputable def deriveH (chain : ChainH) :
    StateT PqxdhRecordLiftWorld.Primitive m (ChainH × RatchetMaterial) := fun before =>
  (fun result => (result, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)) <$>
    simulateQ cell (chainStep chain)

noncomputable def receiveLabelsH :
    QueryImpl (RawCtxChainReceive.ReceiveSpec ChainH ChainH RatchetMaterial
      RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl chain => deriveH cell chain
  | .inr pending => receiveNative backend (.inr (RawCtxInterpretedOpening.toNative
      (RawCtxChainInterpretation.mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain)
        (fun _ => RawCtxSelectedChain.unusedChain) pending)))

noncomputable def sendLabelsH :
    QueryImpl (RawCtxChainSend.SendSpec ChainH ChainH RatchetMaterial
      RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted)
      (StateT PqxdhRecordLiftWorld.Primitive m)
  | .inl chain => deriveH cell chain
  | .inr pending => sendNative backend (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain)
        (fun _ => RawCtxSelectedChain.unusedChain) pending)))

noncomputable def callsH : RawCtxChainOwner.Calls KernelH (StateT PqxdhRecordLiftWorld.Primitive m) :=
  { receive := fun entry requested context => simulateQ (receiveLabelsH cell backend)
      (RawCtxChainReceive.execute entry requested context)
    send := fun entry context => simulateQ (sendLabelsH cell backend) (RawCtxChainSend.execute entry context) }

noncomputable def beaconRecordH (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxMixedOwner.SourceSpec
      (StateT (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State KernelH)
        (StateT PqxdhRecordLiftWorld.Primitive m)) :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
    (RawCtxChainOwner.ownerImpl (callsH cell backend)) decode

noncomputable def serverRecordH {Metadata PeerMetadata : Type}
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxServerMixed.SourceSpec
      (StateT (RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
        (StateT PqxdhRecordLiftWorld.Primitive m)) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
    (RawCtxChainOwner.ownerImpl (callsH cell backend)) associatedData sender route decode
end Records

section WorldRecords
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {P : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

noncomputable def produceH (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames)
    (before : WorldH n) : WorldH n :=
  { before with produced := before.produced ++ frames.map fun frame => (tag, frame) }

noncomputable def serverStepH
    (cell : QueryImpl (CellService.Spec + unifSpec) (StateT (P × Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec
      (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) m)))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) :
    StateT (WorldH n) (StateT P m) (RawCtxServerMixed.SourceSpec.Range query) := fun before previous =>
  match before.server with
  | none => match query with
      | .inl _ => pure ((none, before), previous)
      | .inr _ => pure ((.None, before), previous)
  | some server =>
      (fun result => ((result.1.1.1, produceH (PqxdhDeploymentNative.serverTag query) result.2.2
        { before with server := some { server with records := result.1.1.2 }, primitive := result.1.2 }), result.2.1)) <$>
        (((serverRecordH cell backend PqxdhRefinement.absBytes (fun _ => server.sender) route decode query).run
          server.records).run before.primitive).run (previous, [])

noncomputable def beaconStepH
    (cell : QueryImpl (CellService.Spec + unifSpec) (StateT (P × Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec
      (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) m)))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    StateT (WorldH n) (StateT P m) (RawCtxMixedOwner.SourceSpec.Range query) := fun before previous =>
  match before.owners[owner]? with
  | none => pure ((PqxdhDeploymentNative.absent query, before), previous)
  | some phase =>
      (fun result => ((result.1.1.1, produceH (PqxdhDeploymentNative.beaconTag owner) result.2.2
        { before with
          owners := before.owners.set owner result.1.1.2.1
          ownerRaw := Function.update before.ownerRaw owner result.1.1.2.2
          primitive := result.1.2 }), result.2.1)) <$>
        (((beaconRecordH cell backend decode query).run (phase, before.ownerRaw owner)).run
          before.primitive).run (previous, [])

noncomputable def worldRecordH
    (cell : QueryImpl (CellService.Spec + unifSpec) (StateT (P × Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec
      (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) m)))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (StateT (WorldH n) (StateT P m))
  | .inl (.inl input) => serverStepH cell backend route decode (.inl input)
  | .inl (.inr raw) => serverStepH cell backend route decode (.inr raw)
  | .inr (owner, .inl plaintext) => beaconStepH cell backend decode owner (.inl plaintext)
  | .inr (owner, .inr raw) => beaconStepH cell backend decode owner (.inr raw)

noncomputable def cellH : QueryImpl (CellService.Spec + unifSpec)
    (StateT (P × Frames) (OracleComp (CellService.Spec + unifSpec))) :=
  fun query => StateT.lift ((CellService.Spec + unifSpec).query query)

noncomputable def nativeBackendH {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive
      (StateT (P × Frames) (OracleComp (CellService.Spec + unifSpec)))) := fun query primitive previous =>
  simulateQ (fun coin => (CellService.Spec + unifSpec).query (.inr coin))
    (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve query).run primitive).run previous)

noncomputable def recordClientH {I KemSK E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) :=
  worldRecordH (n := n) cellH (nativeBackendH setup codec reserve) route codec.frameRead
end WorldRecords

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.deriveH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.deriveH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.receiveLabelsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.receiveLabelsH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sendLabelsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sendLabelsH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.callsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.callsH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRecordH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRecordH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.produceH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverStepH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverStepH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconStepH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconStepH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldRecordH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldRecordH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cellH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordClientH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordClientH

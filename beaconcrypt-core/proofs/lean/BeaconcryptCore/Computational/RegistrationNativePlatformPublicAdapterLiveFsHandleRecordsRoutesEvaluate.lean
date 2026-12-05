-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsOwnerEvaluate
/-! The actual Beacon and stored-AD Server routes evaluate through the same owner controller, retaining missing-owner, routing, parsing and phase branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {P : Type}
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (State Phase)
variable {I KemSK E Reader Response : Type} {base : OracleSpec I}
private theorem mapped {A B : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (f : A → B)
    (left : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) (OracleComp CellSpec)) A)
    (right : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp) A)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames)
    (same : simulateQ (CellService.worldZero source root) ((left.run primitive).run previous) = ((right.run primitive).run previous)) :
    simulateQ (CellService.worldZero source root) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous) := by
  simp only [StateT.run_map, simulateQ_map]
  rw [same]

theorem beacon_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State KernelH) (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      ((((beaconRecordH cellH
        (nativeBackendH setup codec reserve) read query).run before).run primitive).run previous) =
    ((((beaconRecordH
      (productionCell setup.source root)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) read query).run before).run primitive).run previous) := by
  rcases before with ⟨phase, attempts⟩
  cases phase with
  | inactive phase =>
    cases query <;> simp only [beaconRecordH,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run]
    all_goals
      change simulateQ (CellService.worldZero setup.source root) (pure _) = _
      rw [simulateQ_pure]
      rfl
  | established shell kernel =>
    simp only [beaconRecordH,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run, bind_pure_comp]
    let owner : RawCtxChainOwner.State KernelH Unit :=
      ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), attempts⟩
    let left := (RawCtxChainOwner.ownerImpl (callsH cellH
      (nativeBackendH setup codec reserve)) shell.identityKeyId read query).run owner
    let right := (RawCtxChainOwner.ownerImpl (callsH
      (productionCell setup.source root)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) shell.identityKeyId read query).run owner
    let f := fun result : RawCtxMixedOwner.SourceSpec.Range query × RawCtxChainOwner.State KernelH Unit =>
      (result.1, (Phase.established shell result.2.kernel, result.2.rawAttempts))
    change simulateQ (CellService.worldZero setup.source root) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
    exact mapped setup.source root f left right primitive previous (owner_source setup codec reserve root shell.identityKeyId read query owner primitive previous)

theorem server_source {Metadata PeerMetadata : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (CellService.worldZero setup.source root)
      ((((serverRecordH cellH
        (nativeBackendH setup codec reserve) associatedData sender route decode query).run before).run primitive).run previous) =
    ((((serverRecordH
      (productionCell setup.source root)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
      associatedData sender route decode query).run before).run primitive).run previous) := by
  cases query with
  | inl request =>
    rcases request with ⟨plaintext, keyId⟩
    cases found : before.server.peers keyId with
    | none =>
      simp only [serverRecordH,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, StateT.run, found]
      change simulateQ (CellService.worldZero setup.source root) (pure _) = _
      rw [simulateQ_pure]
      rfl
    | some peer =>
      simp only [serverRecordH,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, StateT.run, found, bind_pure_comp]
      let owner := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associatedData keyId peer before.rawAttempts
      let left := (RawCtxChainOwner.ownerImpl (callsH cellH
        (nativeBackendH setup codec reserve)) (sender before.server.metadata) (fun _ => none) (.inl plaintext)).run owner
      let right := (RawCtxChainOwner.ownerImpl (callsH
        (productionCell setup.source root)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve))
        (sender before.server.metadata) (fun _ => none) (.inl plaintext)).run owner
      let f := fun result : Option RawCtxSourceSend.Encrypted × RawCtxChainOwner.State KernelH Unit =>
        (result.1, (⟨RawCtxGenericServer.putPeer before.server keyId peer result.2.kernel, result.2.rawAttempts⟩ : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata))
      change simulateQ (CellService.worldZero setup.source root) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
      exact mapped setup.source root f left right primitive previous (owner_source setup codec reserve root (sender before.server.metadata) (fun _ => none) (.inl plaintext) owner primitive previous)
  | inr raw =>
    cases routed : route raw with
    | none =>
      simp only [serverRecordH,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run, routed]
      change simulateQ (CellService.worldZero setup.source root) (pure _) = _
      rw [simulateQ_pure]
      rfl
    | some keyId =>
      cases found : before.server.peers keyId with
      | none =>
        simp only [serverRecordH,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run, routed, found]
        change simulateQ (CellService.worldZero setup.source root) (pure _) = _
        rw [simulateQ_pure]
        rfl
      | some peer =>
        simp only [serverRecordH,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run, routed, found, bind_pure_comp]
        let owner := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associatedData keyId peer before.rawAttempts
        let left := (RawCtxChainOwner.ownerImpl (callsH cellH
          (nativeBackendH setup codec reserve)) (0#u64) decode (.inr raw)).run owner
        let right := (RawCtxChainOwner.ownerImpl (callsH
          (productionCell setup.source root)
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve))
          (0#u64) decode (.inr raw)).run owner
        let f := fun result : core.option.Option RawCtxWholeOwner.Decrypted × RawCtxChainOwner.State KernelH Unit =>
          (result.1, (⟨RawCtxGenericServer.putPeer before.server keyId peer result.2.kernel, result.2.rawAttempts⟩ : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata))
        change simulateQ (CellService.worldZero setup.source root) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
        exact mapped setup.source root f left right primitive previous (owner_source setup codec reserve root (0#u64) decode (.inr raw) owner primitive previous)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.server_source

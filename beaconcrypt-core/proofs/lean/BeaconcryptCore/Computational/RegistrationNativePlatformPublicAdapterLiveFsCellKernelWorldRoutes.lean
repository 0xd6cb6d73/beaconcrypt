-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric
/-! Source interpretation of opaque Beacon and Server record routes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Kernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (State Phase)
variable {P I KemSK E Reader Response : Type} {base : OracleSpec I}

private theorem mapped {A B : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : PqxdhSecretInputKdf.RootOutput) (f : A → B)
    (left : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) (OracleComp (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.CellSpec + unifSpec))) A)
    (right : StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp) A)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames)
    (same : simulateQ (evaluate source start) ((left.run primitive).run previous) = ((right.run primitive).run previous)) :
    simulateQ (evaluate source start) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous) := by
  simp only [StateT.run_map, simulateQ_map]
  rw [same]

theorem beacon_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State Kernel) (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start)
      ((((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon cellQuery
        (nativeBackend setup codec reserve) read query).run before).run primitive).run previous) =
    ((((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve) read query).run before).run primitive).run previous) := by
  rcases before with ⟨phase, attempts⟩
  cases phase with
  | inactive phase =>
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run]
    all_goals
      change simulateQ (evaluate setup.source start) (pure _) = _
      rw [simulateQ_pure]
      rfl
  | established shell kernel =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.beacon,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run, bind_pure_comp]
    let owner : RawCtxChainOwner.State Kernel Unit :=
      ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), attempts⟩
    let left := (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls cellQuery
      (nativeBackend setup codec reserve)) shell.identityKeyId read query).run owner
    let right := (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)) shell.identityKeyId read query).run owner
    let f := fun result : RawCtxMixedOwner.SourceSpec.Range query × RawCtxChainOwner.State Kernel Unit =>
      (result.1, (Phase.established shell result.2.kernel, result.2.rawAttempts))
    change simulateQ (evaluate setup.source start) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
    exact mapped setup.source start f left right primitive previous (owner_source setup codec reserve start shell.identityKeyId read query owner primitive previous)

theorem server_source {Metadata PeerMetadata : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (start : PqxdhSecretInputKdf.RootOutput)
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RawCtxGenericRoleStorage.ServerState Kernel Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P × Frames) :
    simulateQ (evaluate setup.source start)
      ((((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server cellQuery
        (nativeBackend setup codec reserve) associatedData sender route decode query).run before).run primitive).run previous) =
    ((((RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
      associatedData sender route decode query).run before).run primitive).run previous) := by
  cases query with
  | inl request =>
    rcases request with ⟨plaintext, keyId⟩
    cases found : before.server.peers keyId with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, StateT.run, found]
      change simulateQ (evaluate setup.source start) (pure _) = _
      rw [simulateQ_pure]
      rfl
    | some peer =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, StateT.run, found, bind_pure_comp]
      let owner := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associatedData keyId peer before.rawAttempts
      let left := (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls cellQuery
        (nativeBackend setup codec reserve)) (sender before.server.metadata) (fun _ => none) (.inl plaintext)).run owner
      let right := (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve))
        (sender before.server.metadata) (fun _ => none) (.inl plaintext)).run owner
      let f := fun result : Option RawCtxSourceSend.Encrypted × RawCtxChainOwner.State Kernel Unit =>
        (result.1, (⟨RawCtxGenericServer.putPeer before.server keyId peer result.2.kernel, result.2.rawAttempts⟩ : RawCtxGenericRoleStorage.ServerState Kernel Metadata PeerMetadata))
      change simulateQ (evaluate setup.source start) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
      exact mapped setup.source start f left right primitive previous (owner_source setup codec reserve start (sender before.server.metadata) (fun _ => none) (.inl plaintext) owner primitive previous)
  | inr raw =>
    cases routed : route raw with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run, routed]
      change simulateQ (evaluate setup.source start) (pure _) = _
      rw [simulateQ_pure]
      rfl
    | some keyId =>
      cases found : before.server.peers keyId with
      | none =>
        simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run, routed, found]
        change simulateQ (evaluate setup.source start) (pure _) = _
        rw [simulateQ_pure]
        rfl
      | some peer =>
        simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.server,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, StateT.run, routed, found, bind_pure_comp]
        let owner := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.selected associatedData keyId peer before.rawAttempts
        let left := (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls cellQuery
          (nativeBackend setup codec reserve)) (0#u64) decode (.inr raw)).run owner
        let right := (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamicParam.calls
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelDynamic.productionCells setup.source start)
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve))
          (0#u64) decode (.inr raw)).run owner
        let f := fun result : core.option.Option RawCtxWholeOwner.Decrypted × RawCtxChainOwner.State Kernel Unit =>
          (result.1, (⟨RawCtxGenericServer.putPeer before.server keyId peer result.2.kernel, result.2.rawAttempts⟩ : RawCtxGenericRoleStorage.ServerState Kernel Metadata PeerMetadata))
        change simulateQ (evaluate setup.source start) (((f <$> left).run primitive).run previous) = (((f <$> right).run primitive).run previous)
        exact mapped setup.source start f left right primitive previous (owner_source setup codec reserve start (0#u64) decode (.inr raw) owner primitive previous)

#guard_full_output_values server_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.owner_source]
#guard_full_output_values beacon_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldGeneric.owner_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWorldRoutes.server_source

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlChainSend
/-! Actual stored Server and established Beacon sends publish the SAME returned opaque kernel and complete callback states, preserving their original authenticated metadata and routing. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- The actual selected Server send uses the stored AD and publishes the SAME returned kernel and unchanged receive-attempt count, keeping all base effects. -/
theorem stored_server_send_run {Metadata PeerMetadata : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (calls : RawCtxChainOwner.Calls KernelH m) (associated : PeerMetadata → Pqxdh.Bytes)
    (sender : Metadata → U64) (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64)
    (before : RawCtxGenericRoleStorage.ServerState KernelH Metadata PeerMetadata)
    (peer : RawCtxGenericRoleStorage.Peer KernelH PeerMetadata)
    (found : before.server.peers keyId = some peer) (nonempty : plaintext.isEmpty = false) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
      (RawCtxChainOwner.ownerImpl calls) associated sender route decode (.inl (plaintext, keyId))).run before) =
      (fun result => (result.2, ⟨RawCtxGenericServer.putPeer before.server keyId peer result.1, before.rawAttempts⟩)) <$>
        calls.send peer.kernel ⟨plaintext, keyId, sender before.server.metadata, associated peer.metadata⟩ := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send,
    found, RawCtxChainOwner.ownerImpl]
  simp only [RawCtxChainOwner.sendOwner, nonempty, Bool.false_eq_true, ite_false,
    bind_pure_comp, Functor.map_map]
  rfl

/-- The actual established Beacon send preserves its shell and receive-attempt count while publishing the SAME actual returned kernel, including a None reply. -/
theorem stored_beacon_send_run {m : Type → Type} [Monad m] [LawfulMonad m]
    (calls : RawCtxChainOwner.Calls KernelH m) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH) (attempts : Nat)
    (nonempty : plaintext.isEmpty = false) :
    ((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
      (RawCtxChainOwner.ownerImpl calls) decode (.inl plaintext)).run (.established shell kernel, attempts)) =
      (fun result => (result.2,
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell result.1, attempts))) <$>
        calls.send kernel ⟨plaintext, shell.control.server_binding.identity_key_id,
          shell.identityKeyId, PqxdhRefinement.absBytes shell.associatedData⟩ := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
    RawCtxChainOwner.ownerImpl]
  simp only [RawCtxChainOwner.sendOwner, nonempty, Bool.false_eq_true, ite_false,
    bind_pure_comp, Functor.map_map]
  rfl

/-- The actual full World Server send publishes the SAME stored peer kernel, primitive cache/counts, platform poststate and attempted frames; unrelated World fields remain actual. -/
theorem world_server_send_run {n : Nat} {P : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (cell : QueryImpl (CellService.Spec + unifSpec)
      (StateT (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive
      (StateT (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) m)))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : WorldH n) (previous : P)
    (server : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server KernelH)
    (peer : RawCtxGenericRoleStorage.Peer KernelH (Array U8 151#usize))
    (serverFound : before.server = some server) (peerFound : server.records.server.peers keyId = some peer)
    (nonempty : plaintext.isEmpty = false) :
    ((serverStepH cell backend route decode (.inl (plaintext, keyId))).run before).run previous =
      (fun result => ((result.1.1.2, produceH (PqxdhDeploymentNative.serverTag (.inl (plaintext, keyId))) result.2.2
        {before with server := some {server with records := ⟨RawCtxGenericServer.putPeer server.records.server keyId peer result.1.1.1, server.records.rawAttempts⟩}, primitive := result.1.2}), result.2.1)) <$>
        (((callsH cell backend).send peer.kernel
          ⟨plaintext, keyId, server.sender, PqxdhRefinement.absBytes peer.metadata⟩).run before.primitive).run (previous, []) := by
  have inner := congrArg (fun work : StateT PqxdhRecordLiftWorld.Primitive
      (StateT (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) m)
      (Option RawCtxSourceSend.Encrypted ×
        RawCtxGenericRoleStorage.ServerState KernelH Unit (Array U8 151#usize)) =>
        (work.run before.primitive).run (previous, []))
    (stored_server_send_run (callsH cell backend) PqxdhRefinement.absBytes
      (fun _ : Unit => server.sender) route decode plaintext keyId server.records peer peerFound nonempty)
  simp only [StateT.run_map] at inner
  simp only [StateT.run] at inner
  simp only [StateT.run, serverStepH, serverFound, serverRecordH]
  rw [inner, Functor.map_map]

/-- The actual full World Beacon send updates its real physical owner with the SAME returned kernel and retains full primitive/P/frame state and the original shell. -/
theorem world_beacon_send_run {n : Nat} {P : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (cell : QueryImpl (CellService.Spec + unifSpec)
      (StateT (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) m))
    (backend : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive
      (StateT (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) m)))
    (decode : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes) (owner : Nat)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH) (before : WorldH n) (previous : P)
    (found : before.owners[owner]? = some (.established shell kernel)) (nonempty : plaintext.isEmpty = false) :
    ((beaconStepH cell backend decode owner (.inl plaintext)).run before).run previous =
      (fun result => ((result.1.1.2, produceH (PqxdhDeploymentNative.beaconTag owner) result.2.2
        {before with owners := before.owners.set owner (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell result.1.1.1), ownerRaw := Function.update before.ownerRaw owner (before.ownerRaw owner), primitive := result.1.2}), result.2.1)) <$>
        (((callsH cell backend).send kernel
          ⟨plaintext, shell.control.server_binding.identity_key_id, shell.identityKeyId,
            PqxdhRefinement.absBytes shell.associatedData⟩).run before.primitive).run (previous, []) := by
  have inner := congrArg (fun work : StateT PqxdhRecordLiftWorld.Primitive
      (StateT (P × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) m)
      (Option RawCtxSourceSend.Encrypted ×
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State KernelH) =>
        (work.run before.primitive).run (previous, []))
    (stored_beacon_send_run (callsH cell backend) decode plaintext shell kernel (before.ownerRaw owner) nonempty)
  simp only [StateT.run_map] at inner
  simp only [StateT.run] at inner
  simp only [StateT.run, beaconStepH, found, beaconRecordH]
  rw [inner, Functor.map_map]

section H
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Reader Response I : Type}
variable {base : OracleSpec I}

/-- The actual ordinary World work rejoins its SAME complete reached World and platform into H while retaining provider, root cache and all other native fields. -/
theorem record_work_h_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.RecordSpec .O).Domain) (before : StateH n source P KemSK) :
    (recordWorkH setup codec reserve route query).run before =
      (fun actual => (actual.1.1,
        (({before.1.1 with server := {before.1.1.server with world := {before.1.1.server.world with world := actual.1.2}}, platform := actual.2}, before.1.2), before.2))) <$>
        (((guardedRecordH setup codec reserve route query).run before.1.1.server.world.world).run before.1.1.platform) := by
  simp only [StateT.run, recordWorkH, nativeWorkH, Functor.map_map]

/-- Every actual Server H send preserves its original size-refusal branch and masks only the reached uniform accounting coordinate after the SAME full World/platform callback. -/
theorem record_h_server_send_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (plaintext : Pqxdh.Bytes) (keyId : U64) (before : StateH n source P KemSK) :
    (recordH setup codec reserve route (.inl (.inl (plaintext, keyId)))).run before =
      (fun actual => (actual.1.1,
        ((maskNativeH {before.1.1 with server := {before.1.1.server with world := {before.1.1.server.world with world := actual.1.2}}, platform := actual.2}, before.1.2), before.2))) <$>
        (((guardedRecordH setup codec reserve route (.inl (.inl (plaintext, keyId)))).run before.1.1.server.world.world).run before.1.1.platform) := by
  simp only [StateT.run, recordH, finishNativeH, recordWorkH, nativeWorkH, Functor.map_map]

/-- A present public Beacon send routes through that SAME stored physical owner after the original entrance mask, then commits the SAME full reached World/platform with the original postmask. -/
theorem record_h_beacon_send_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (plaintext : Pqxdh.Bytes) (owner : Nat) (before : StateH n source P KemSK)
    (selected : RegistrationNativeBeaconFrontend.Owner source) (found : before.1.1.beacons[owner]? = some selected) :
    (recordH setup codec reserve route (.inr (owner, .inl plaintext))).run before =
      (fun actual => (actual.1.1,
        ((maskNativeH {(maskNativeH before.1.1) with server := {(maskNativeH before.1.1).server with world := {(maskNativeH before.1.1).server.world with world := actual.1.2}}, platform := actual.2}, before.1.2), before.2))) <$>
        (((guardedRecordH setup codec reserve route (.inr (selected.worldOwner, .inl plaintext))).run
          (maskNativeH before.1.1).server.world.world).run (maskNativeH before.1.1).platform) := by
  simp only [recordH, StateT.run_bind]
  simp only [StateT.run, getNativeH, nativeWorkH, map_pure, pure_bind]
  have maskedFound : (maskNativeH before.1.1).beacons[owner]? = some selected := found
  rw [maskedFound]
  simp only [StateT.run, finishNativeH, recordWorkH, nativeWorkH, Functor.map_map]
  change (fun result : Option RawCtxSourceSend.Encrypted × StateH n source P KemSK =>
      (result.1, ((maskNativeH result.2.1.1, result.2.1.2), result.2.2))) <$>
    ((fun actual : (Option RawCtxSourceSend.Encrypted × WorldH n) × P =>
      (actual.1.1, (({(maskNativeH before.1.1) with server := {(maskNativeH before.1.1).server with world := {(maskNativeH before.1.1).server.world with world := actual.1.2}}, platform := actual.2}, before.1.2), before.2))) <$>
      (((guardedRecordH setup codec reserve route (.inr (selected.worldOwner, .inl plaintext))).run
        (maskNativeH before.1.1).server.world.world).run (maskNativeH before.1.1).platform)) = _
  exact Functor.map_map _ _ _

/-- Missing public Beacon send retains the actual entrance mask and complete provider/root-cache state, without a record callback. -/
theorem record_h_missing_beacon_send_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (plaintext : Pqxdh.Bytes) (owner : Nat) (before : StateH n source P KemSK)
    (missing : before.1.1.beacons[owner]? = none) :
    (recordH setup codec reserve route (.inr (owner, .inl plaintext))).run before =
      pure (none, ((maskNativeH before.1.1, before.1.2), before.2)) := by
  simp only [recordH, StateT.run_bind]
  simp only [StateT.run, getNativeH, nativeWorkH, map_pure, pure_bind]
  have maskedMissing : (maskNativeH before.1.1).beacons[owner]? = none := missing
  rw [maskedMissing]
  rfl

end H

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.stored_server_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.stored_server_send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.stored_beacon_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.stored_beacon_send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_server_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_server_send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_beacon_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_beacon_send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_work_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_work_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_h_server_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_h_server_send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_h_beacon_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_h_beacon_send_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_h_missing_beacon_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.record_h_missing_beacon_send_run

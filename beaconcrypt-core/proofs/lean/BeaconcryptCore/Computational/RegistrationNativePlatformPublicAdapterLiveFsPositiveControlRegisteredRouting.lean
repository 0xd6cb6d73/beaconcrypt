-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFinishMetadata
/-! The SAME initialized registration-client witness retains both installed opaque role kernels and the actual public Beacon route/private identity seed through complete Finish, before the original warm-up and Test. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
variable {n : Nat}

private theorem metadata_lookup {source : RegistrationNativeMldsa.Source}
    (before after : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : before[index]? = some owner)
    (kept : after.map RegistrationNativeOwnerFields.metadata = before.map RegistrationNativeOwnerFields.metadata) :
    ∃ current, after[index]? = some current ∧
      RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner := by
  have lookup : (after[index]?).map RegistrationNativeOwnerFields.metadata =
      some (RegistrationNativeOwnerFields.metadata owner) := by
    simpa [found] using congrArg (fun owners => owners[index]?) kept
  cases selected : after[index]? with
  | none => simp [selected] at lookup
  | some current =>
    refine ⟨current, rfl, ?_⟩
    simpa [selected] using lookup

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The SAME actual public registration prefix supports the complete initialized client and retains both installed role kernels and public Beacon zero private metadata through Finish, together with its literal private bookkeeping. -/
theorem registered_client_routed_kernels
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (seed root : PqxdhSecretInputKdf.RootOutput) (empty : ready.initial.state.beacons = [])
    (registered : RegisteredPrefixSupports ready.initial direction stop
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
      ready.initial.public.mldsaPublic ready.initial.public.serverKeyId seed root initialClientH) :
    ∃ (application : Pqxdh.Bytes) (client : StateG CellService.Handle source Unit) (after : StateH n source Unit Unit),
      (some application, (client, after)) ∈ support (simulateQ
        (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
        (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
          (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P)
            (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
              (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519)
              publication.mldsaPublic publication.serverKeyId)))) ∧
      client.history = ⟨5, []⟩ ∧ client.snapshots = [] ∧ client.flag = false ∧
      client.ledger.ledger.test = none ∧ client.ledger.ledger.fresh = [] ∧ ServerInitialKernelAt 1#u64 after ∧
        ∃ (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : PqxdhRecordLiftInterface.BeaconShell),
          after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = seed ∧
          (physicalRosterH after)[owner.worldOwner]? = some (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell
          (PqxdhServerAuthBeaconFirstOpening.published
            (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1))) := by
  rcases registered with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed,
    responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral,
    preparation, authenticated, newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter,
    rawFields, ad, completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster,
    finished, finishReply, installed, allFlags, rawFinished, c1, c2, c3, c4, c5,
    c1eq, c2eq, c3eq, c4eq, responseFits, c5eq, fullSupport⟩
  let cfg := controlRuntime ready.initial controlPrepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  have atBuild := build_h_zero_kernel cfg
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    direction stop token RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload
    1#u64 response acceptedAfter builtAfter sessions rooted built
  have sameStore := finish_h_server_store cells cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge true
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    0 _ _ builtAfter _ (allFlags true).2
  rcases atBuild with ⟨server, peer, stored, lookup, sendSequence, receiveSequence, sendChain, receiveChain⟩
  have finalKernel : ServerInitialKernelAt 1#u64
      (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
        finished.1.1.2 finished.1.2 finished.2.2) :=
    ⟨server, peer, sameStore.trans stored, lookup, sendSequence, receiveSequence, sendChain, receiveChain⟩
  have ownerZero : (cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())).1.1.beacons.length = 0 := by
    change ready.initial.state.beacons.length = 0
    rw [empty]
    rfl
  rw [ownerZero] at builtFound
  have kept := metadata_finish_h cells cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge true
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    0 _ _ builtAfter _ (allFlags true).2
  obtain ⟨finalOwner, finalFound, sameMetadata⟩ := metadata_lookup builtAfter.1.1.beacons
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
      finished.1.1.2 finished.1.2 finished.2.2).1.1.beacons 0 currentOwner builtFound kept
  have savedSeed : finalOwner.identitySeed = seed := by
    have same := congrArg (fun owner => owner.identitySeed) sameMetadata
    exact same.trans currentSeed
  have sameWorldOwner : finalOwner.worldOwner = currentOwner.worldOwner :=
    congrArg (fun owner => owner.worldOwner) sameMetadata
  have finalBeacon : ∃ (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : PqxdhRecordLiftInterface.BeaconShell),
      (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
        finished.1.1.2 finished.1.2 finished.2.2).1.1.beacons[0]? = some owner ∧ owner.identitySeed = seed ∧
      (physicalRosterH (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
        finished.1.1.2 finished.1.2 finished.2.2))[owner.worldOwner]? = some (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell
          (PqxdhServerAuthBeaconFirstOpening.published
            (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1))) := by
    refine ⟨finalOwner,
      ⟨completed.candidate.assigned_key_id,
        ⟨completed.candidate.server_binding, completed.candidate.assigned_key_id⟩,
        (RegistrationPublication.completedBinding completed.binding completed.candidate.assigned_key_id).associated_data⟩,
      finalFound, savedSeed, ?_⟩
    change (physicalRosterH finished.2.2)[finalOwner.worldOwner]? = _
    rw [sameWorldOwner, installed, List.getElem?_set_self', physical]
    rfl
  refine ⟨TranscriptAuthParts.absSlice descriptor.application, c5,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH finished.1.1.2 finished.1.2 finished.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_, finalKernel, finalBeacon⟩
  · rw [control_handle_ordinary_run]
    exact fullSupport
  all_goals rw [c5eq, c4eq, c3eq, c2eq, c1eq]
  all_goals rfl

/-- ONE original physical packet, its OWN Ready and ONE original Prepared support the unchanged complete registration client and both installed role kernels with actual public Beacon zero/private-seed routing before warm-up or Test. -/
theorem physical_prepared_registered_routed_kernels_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧
          ∃ (application : Pqxdh.Bytes) (client : StateG CellService.Handle source Unit) (after : StateH n source Unit Unit),
            (some application, (client, after)) ∈ support (simulateQ
              (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
              (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
                (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P)
                  (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
                    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519)
                    publication.mldsaPublic publication.serverKeyId)))) ∧
            client.history = ⟨5, []⟩ ∧ client.snapshots = [] ∧ client.flag = false ∧
            client.ledger.ledger.test = none ∧ client.ledger.ledger.fresh = [] ∧ ServerInitialKernelAt 1#u64 after ∧
        ∃ (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : PqxdhRecordLiftInterface.BeaconShell),
          after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = beaconSeed ∧
          (physicalRosterH after)[owner.worldOwner]? = some (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell
          (PqxdhServerAuthBeaconFirstOpening.published
            (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1))) := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_public_registered_supported (n := n) serverSeed beaconSeed root direction stop
  exact ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared,
    registered_client_routed_kernels ready direction stop beaconSeed root owners actualPrefix⟩

end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_client_routed_kernels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_client_routed_kernels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_routed_kernels_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_routed_kernels_supported

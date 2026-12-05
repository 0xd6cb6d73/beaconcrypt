-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootedRegistration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPublicRoutingFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPublicRoutingPreservation
/-! The same chosen registration run retains both literal selected-root client entries together with actual installed kernels and public Beacon metadata. -/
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

private theorem rooted_metadata_lookup {source : RegistrationNativeMldsa.Source}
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
theorem rooted_client_kernels
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (seed root : PqxdhSecretInputKdf.RootOutput) (empty : ready.initial.state.beacons = [])
    (registered : RootedRegistrationSupports ready.initial direction stop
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
      client.ledger.ledger.test = none ∧ client.ledger.ledger.fresh = [] ∧
      client.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
      client.roots (.beacon 0) = some ⟨.beacon, .root, none⟩ ∧
      PublicRoutingFacts (controlRuntime ready.initial controlPrepared).setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        client.ledger.ledger.transcript
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster after.1.1.beacons) ∧
      ServerInitialKernelAt 1#u64 after ∧
        ∃ (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : PqxdhRecordLiftInterface.BeaconShell),
          after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = seed ∧
          (physicalRosterH after)[owner.worldOwner]? = some (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell
          (PqxdhServerAuthBeaconFirstOpening.published
            (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1))) := by
  rcases registered with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, part1⟩
  rcases part1 with ⟨created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, part2⟩
  rcases part2 with ⟨vacant, response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, part3⟩
  rcases part3 with ⟨phase, currentMetadata, currentSeed, responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated, newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter, rawFields, part4⟩
  rcases part4 with ⟨ad, completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster, finished, finishReply, installed, lastRoot, allFlags, rawFinished, c1, c2, c3, part5⟩
  rcases part5 with ⟨c4, c5, c1eq, c2eq, c3eq, c4eq, responseFits, c5eq, fullSupport⟩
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
  obtain ⟨finalOwner, finalFound, sameMetadata⟩ := rooted_metadata_lookup builtAfter.1.1.beacons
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
  have tableFacts : c5.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
      c5.roots (.beacon 0) = some ⟨.beacon, .root, none⟩ := by
    rw [c5eq, c4eq]
    have tables := registration_client_roots token acceptedAfter builtAfter c3
      (TranscriptAuthParts.absSlice response) (TranscriptAuthParts.absSlice descriptor.application)
      (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice response) responseFits)
      finished.2.1 sessions rooted
    rw [lastRoot] at tables
    exact tables
  have ownerHandle := control_created_owner_handle ready.initial cells 0
    (cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())).1.1.parsedAccepts
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
    ready.initial.public.mldsaPublic ready.initial.public.serverKeyId
    (some (cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())).1.1.beacons.length, [])
    createdAfter owner created ownerFound
  obtain ⟨selectedOwner, selectedFound, selectedPq⟩ := control_raw_bundle_packet_pq ready.initial controlPrepared
    (controlWorld direction) stop 0 createdAfter.1.1.parsedAccepts
    (cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())).1.1.beacons.length
    createdAfter published (TranscriptAuthParts.absSlice bytes) [] packet decoded bundled
  have sameOwner : selectedOwner = owner := Option.some.inj (selectedFound.symm.trans ownerFound)
  rw [sameOwner] at selectedPq
  have keysPublic : keys.pqKey = owner.kemPublic := by
    simpa only [tupleRead, Option.map_some, Option.some.injEq] using selectedPq
  have samePublic : finalOwner.kemPublic = owner.kemPublic :=
    congrArg (fun actual => actual.kemPublic) (sameMetadata.trans currentMetadata)
  have sameHandle : finalOwner.kemHandle = owner.kemHandle :=
    congrArg (fun actual => actual.kemHandle) (sameMetadata.trans currentMetadata)
  have verified := accept_h_public_keys cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge true cfg.reserveRegistration 0 packet
    (CellService.impl cfg.setup.source (controlWorld direction) stop)
    (cfg.setup.joint.publicKeys seed).ed25519 keys identityRead tupleRead
    published acceptedAfter 0 [some .root] accepted
  let initRaw := RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice bytes) fits
  let responseRaw := RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice response) responseFits
  have initBytes : TranscriptAuthParts.absSlice initRaw = TranscriptAuthParts.absSlice bytes := raw_finish_plaintext_bytes _ fits
  have responseBytes : TranscriptAuthParts.absSlice responseRaw = TranscriptAuthParts.absSlice response := raw_finish_plaintext_bytes _ responseFits
  have transcript := ordinary_five_routing_transcript
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519).to_slice
    ready.initial.public.mldsaPublic.to_slice initRaw responseRaw ready.initial.public.serverKeyId
    (⟨TranscriptAuthParts.absSlice response, 1#u64⟩ : PqxdhServerRegistrationPublication.Response)
    (TranscriptAuthParts.absSlice descriptor.application) finished.2.1
    (cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ()))
    createdAfter published acceptedAfter builtAfter initialClientH c1 c2 c3 c4 c5 rfl responseBytes
    (by simpa only [ownerZero] using c1eq)
    (by
      have bundledZero := c2eq
      change c2 = ordinaryAfterH (.bundle ready.initial.state.beacons.length)
        (some (TranscriptAuthParts.absSlice bytes)) [] createdAfter c1 at bundledZero
      rw [empty] at bundledZero
      change c2 = ordinaryAfterH (.bundle 0)
        (some (TranscriptAuthParts.absSlice bytes)) [] createdAfter c1 at bundledZero
      simpa only [initBytes] using bundledZero)
    c3eq c4eq (by simpa only [ownerZero] using c5eq)
  have routing : PublicRoutingFacts cfg.setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      c5.ledger.ledger.transcript
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster
        (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
          finished.1.1.2 finished.1.2 finished.2.2).1.1.beacons) := by
    refine ⟨_, _, _, _, _, packet, _, keys, RegistrationNativeWire.responsePacket responseView, [],
      transcript, ?_, verified, responseDecoded, ?_, ?_⟩
    · rw [initBytes]
      exact decoded
    · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster,
        List.getElem?_map, finalFound, Option.map_some]
      exact congrArg some (samePublic.trans keysPublic.symm)
    · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster,
        List.getElem?_map, finalFound, Option.map_some]
      exact congrArg some (sameHandle.trans ownerHandle)
  refine ⟨TranscriptAuthParts.absSlice descriptor.application, c5,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH finished.1.1.2 finished.1.2 finished.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_, tableFacts.1, tableFacts.2, routing, finalKernel, finalBeacon⟩
  · rw [control_handle_ordinary_run]
    exact fullSupport
  all_goals rw [c5eq, c4eq, c3eq, c2eq, c1eq]
  all_goals rfl

/-- ONE original physical packet, its OWN Ready and ONE original Prepared support the unchanged complete registration client and both installed role kernels with actual public Beacon zero/private-seed routing before warm-up or Test. -/
theorem physical_prepared_rooted_client_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
            client.ledger.ledger.test = none ∧ client.ledger.ledger.fresh = [] ∧
      client.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
      client.roots (.beacon 0) = some ⟨.beacon, .root, none⟩ ∧
      PublicRoutingFacts (controlRuntime ready.initial controlPrepared).setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        client.ledger.ledger.transcript
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster after.1.1.beacons) ∧
      ServerInitialKernelAt 1#u64 after ∧
        ∃ (owner : RegistrationNativeBeaconFrontend.Owner source) (shell : PqxdhRecordLiftInterface.BeaconShell),
          after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = beaconSeed ∧
          (physicalRosterH after)[owner.worldOwner]? = some (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase.established shell
          (PqxdhServerAuthBeaconFirstOpening.published
            (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1))) := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_rooted_registration_supported (n := n) serverSeed beaconSeed root direction stop
  obtain ⟨edPin, mlPin, keyId⟩ := control_ready_public_pin physical ready returned
  have publicPrefix : RootedRegistrationSupports ready.initial direction stop
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
      ready.initial.public.mldsaPublic ready.initial.public.serverKeyId beaconSeed root initialClientH := by
    rw [edPin, mlPin, keyId]
    exact actualPrefix
  exact ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared,
    rooted_client_kernels ready direction stop beaconSeed root owners publicPrefix⟩

private theorem rooted_finish_then_supported {S : Type}
    (cells : QueryImpl CellSpec ProbComp)
    (handler : QueryImpl (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
      (StateT S (OracleComp CellSpec)))
    (firstWork : OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P) (Option Pqxdh.Bytes))
    (next : OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P) (Option RawCtxSourceSend.Encrypted))
    (before middle : S) (application : Pqxdh.Bytes) (sent : Option RawCtxSourceSend.Encrypted × S)
    (prefixMember : (some application, middle) ∈ support (simulateQ cells ((simulateQ handler firstWork).run before)))
    (nextMember : sent ∈ support (simulateQ cells ((simulateQ handler next).run middle))) :
    (some application, sent.2) ∈ support (simulateQ cells
      ((simulateQ handler (do
        let finished ← firstWork
        match finished with
        | none => pure none
        | some application => do
            let _ ← next
            pure (some application))).run before)) := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
  refine ⟨(some application, middle), prefixMember, ?_⟩
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, mem_support_bind_iff]
  exact ⟨sent, nextMember, by simp⟩

/-- ONE original physical packet, its OWN Ready and ONE original Prepared support the unchanged initialized registration/Finish/warmup prefix at depth two, retaining the direct chosen private seed and complete pre-Test client history. -/
theorem physical_prepared_rooted_warmup_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
                  (registeredWarmupClient direction 3#u64 publication)))) ∧
            SenderAt direction 2 after ∧
            client.history.position = 5 + RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmupCount direction 3#u64 ∧
            client.history.observations = [] ∧ client.snapshots = [] ∧ client.flag = false ∧
            client.ledger.ledger.test = none ∧ client.ledger.ledger.fresh = [] ∧
            client.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
            client.roots (.beacon 0) = some ⟨.beacon, .root, none⟩ ∧
            PublicRoutingFacts (controlRuntime ready.initial controlPrepared).setup.source.crypto
              (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
              client.ledger.ledger.transcript
              (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster after.1.1.beacons) ∧
            ∃ owner : RegistrationNativeBeaconFrontend.Owner source,
              after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = beaconSeed := by
  obtain ⟨physical, physicalMember, ready, returned, initialSeed, empty, prepared, preparedMember, preparedEq,
      application, client, after, prefixMember, history, snapshots, flag, test, fresh, serverRoot, beaconRoot, routing, server,
      owner, shell, found, savedSeed, installed⟩ :=
    physical_prepared_rooted_client_supported (n := n) serverSeed beaconSeed root direction stop
  let cfg := controlRuntime ready.initial controlPrepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  let handler := ordinaryClientH cfg 0 controlTarget ready.initial.public.serverKeyId ⟨0, 0⟩ (some 0)
  obtain ⟨warmed, warmMember, atDepth, beacons, front, roots, parsed, provider, cache,
      clientRoots, newSnapshots, position, observations, newFlag, newTest, newFresh, nonnull⟩ :=
    control_original_warmup_supported ready.initial controlPrepared (controlWorld direction) stop
      0 controlTarget ready.initial.public.serverKeyId ⟨0, 0⟩ (some 0) direction client after
      server owner shell found installed
  obtain ⟨later, extended⟩ := warmup_h_inner_prefix cfg cells 0 controlTarget
    ready.initial.public.serverKeyId ⟨0, 0⟩ (some 0) direction 3#u64 client after warmed warmMember
  have warmedRouting : PublicRoutingFacts cfg.setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      warmed.2.1.ledger.ledger.transcript
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster warmed.2.2.1.1.beacons) := by
    rw [beacons, extended]
    exact public_routing_append _ _ _ _ later routing
  have first : (some application, (client, after)) ∈ support (simulateQ cells
      ((simulateQ handler
        (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
          (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
          ready.initial.public.mldsaPublic ready.initial.public.serverKeyId)).run
        (initialClientH, cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())))) := by
    rw [control_handle_ordinary_run] at prefixMember
    exact prefixMember
  have joined := rooted_finish_then_supported cells handler
    (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
      ready.initial.public.mldsaPublic ready.initial.public.serverKeyId)
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction 3#u64)
    (initialClientH, cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ()))
    (client, after) application warmed first warmMember
  refine ⟨physical, physicalMember, ready, returned, initialSeed, empty, prepared, preparedMember, preparedEq,
    application, warmed.2.1, warmed.2.2, ?_, atDepth, ?_, ?_, newSnapshots.trans snapshots,
    newFlag.trans flag, newTest.trans test, newFresh.trans fresh,
    (congrFun clientRoots (.serverPeer 1#u64)).trans serverRoot,
    (congrFun clientRoots (.beacon 0)).trans beaconRoot, warmedRouting, owner, ?_, savedSeed⟩
  · rw [control_handle_ordinary_run]
    exact joined
  · simpa only [history] using position
  · exact observations.trans (congrArg (fun value => value.observations) history)
  · rw [beacons]
    exact found


end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_client_kernels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_client_kernels
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_client_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_client_supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_warmup_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_warmup_supported

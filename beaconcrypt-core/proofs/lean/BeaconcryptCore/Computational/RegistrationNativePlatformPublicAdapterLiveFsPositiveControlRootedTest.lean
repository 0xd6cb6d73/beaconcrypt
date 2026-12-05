-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootedClient
/-! The same original physical registration prefix, warmup and ONE original Test retain their complete joint result. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat}

/-- The original role of the one-session Test retains its actual root and optional Server token session. -/
def rootedTestInfo : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction →
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info CellService.Handle
  | .serverToBeacon => ⟨.server, .root, some 0⟩
  | .beaconToServer => ⟨.beacon, .root, none⟩

/-- The exact original pre-call snapshot uses the selected actual client root, depth two and unchanged public roster. -/
theorem rooted_test_snapshot
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (value : Fin 2)
    (reply : Option RawCtxSourceSend.Encrypted)
    (before : StateH n source Unit Unit) (client : StateG CellService.Handle source Unit)
    (started : SenderAt direction 2 before) (empty : client.snapshots = [])
    (serverRoot : client.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩)
    (beaconRoot : client.roots (.beacon 0) = some ⟨.beacon, .root, none⟩) :
    (testAfterH direction value reply before client).snapshots =
      [⟨⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice,
          client.ledger.transcript.length + client.history.observations.length⟩,
        some 2, some (rootedTestInfo direction),
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons⟩] := by
  apply test_snapshot_origin_eq direction value reply before client (rootedTestInfo direction) started empty
  cases direction with
  | serverToBeacon => exact serverRoot
  | beaconToServer => exact beaconRoot

/-- ONE original physical packet, its OWN Ready and ONE original Prepared support the full unchanged registration/warmup/ONE-Test client at the same complete states. -/
theorem physical_prepared_rooted_test_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) (value : Fin 2) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧
          ∃ (application : Pqxdh.Bytes) (client : StateG CellService.Handle source Unit)
            (before : StateH n source Unit Unit) (reply : Option RawCtxSourceSend.Encrypted)
            (after : StateH n source Unit Unit),
            (some application, (client, before)) ∈ support (simulateQ
              (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
              (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
                (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P)
                  (registeredWarmupClient direction 3#u64 publication)))) ∧
            (reply, (testAfterH direction value reply before client, after)) ∈ support (simulateQ
              (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
              (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
                (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary direction 3#u64))) ∧
            SenderAt direction 2 before ∧ SenderAt direction 3 after ∧ reply ≠ none ∧
            client.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
            client.roots (.beacon 0) = some ⟨.beacon, .root, none⟩ ∧
            client.snapshots = [] ∧ client.history.observations = [] ∧
            (testAfterH direction value reply before client).history.observations = [] ∧
            (testAfterH direction value reply before client).flag = false ∧
            (testAfterH direction value reply before client).ledger.ledger.fresh = [] ∧
            (testAfterH direction value reply before client).ledger.ledger.test =
              some ⟨decide (value = (1 : Fin 2)),
                RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, 1⟩ ∧
            (testAfterH direction value reply before client).snapshots =
              [⟨⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
                  RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
                  RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice,
                  client.ledger.transcript.length + client.history.observations.length⟩,
                some 2, some (rootedTestInfo direction),
                RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons⟩] ∧
            PublicRoutingFacts (controlRuntime ready.initial controlPrepared).setup.source.crypto
              (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
              client.ledger.ledger.transcript
              (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons) ∧
            ∃ owner : RegistrationNativeBeaconFrontend.Owner source,
              after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = beaconSeed := by
  obtain ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    application, client, before, priorMember, started, position, observations, snapshots, flag, untested, fresh, serverRoot, beaconRoot,
    routing, owner, found, privateSeed⟩ :=
      physical_prepared_rooted_warmup_supported (n := n) serverSeed beaconSeed root direction stop
  obtain ⟨actual, testMember, nonnull, reached, beacons, front, roots, parsed, provider, cache⟩ :=
    control_first_test_supported ready.initial controlPrepared (controlWorld direction) stop 0 controlTarget
      ready.initial.public.serverKeyId ⟨0, 0⟩ (some controlTarget.2.val) direction value client before started untested
  obtain ⟨test, keepFresh, keepRoots, nextPosition, keepObservations, keepFlag⟩ :=
    test_after_fields direction value actual.1 before client
  refine ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    application, client, before, actual.1, actual.2, priorMember, ?_, started, reached, nonnull,
    serverRoot, beaconRoot, snapshots, observations, keepObservations.trans observations, keepFlag.trans flag,
    keepFresh.trans fresh, test,
    rooted_test_snapshot direction value actual.1 before client started snapshots serverRoot beaconRoot, routing, owner, ?_, privateSeed⟩
  · rw [original_test_after_registered_warmup, simulateQ_bind, mem_support_bind_iff]
    refine ⟨(some application, (client, before)), priorMember, ?_⟩
    exact testMember
  · rw [beacons]
    exact found

/-- The SAME physical packet, OWN Ready and ONE Prepared support the entire original control client including its two final reads. -/
theorem physical_prepared_rooted_reads_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (value : Fin 2) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧
          ∃ (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
            (reply : Option RawCtxSourceSend.Encrypted) (after : StateH n source Unit Unit),
            (reply, (testAfterH direction value reply before client, after)) ∈ support (simulateQ
              (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source
                (controlWorld direction) (stopFrom direction 2) + CellService.coins)
              (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
                (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary direction 3#u64))) ∧
            (reply, (postReadClient (controlRuntime ready.initial controlPrepared) direction
                (testAfterH direction value reply before client) after,
                ((maskNativeH after.1.1, after.1.2), after.2))) ∈ support (simulateQ
              (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source
                (controlWorld direction) (stopFrom direction 2) + CellService.coins)
              (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
                (controlAdversary direction))) ∧
            SenderAt direction 2 before ∧ SenderAt direction 3 after ∧ reply ≠ none ∧
            client.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
            client.roots (.beacon 0) = some ⟨.beacon, .root, none⟩ ∧
            client.snapshots = [] ∧ client.history.observations = [] ∧
            (testAfterH direction value reply before client).history.observations = [] ∧
            (testAfterH direction value reply before client).flag = false ∧
            (testAfterH direction value reply before client).ledger.ledger.fresh = [] ∧
            (testAfterH direction value reply before client).ledger.ledger.test =
              some ⟨decide (value = (1 : Fin 2)),
                RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, 1⟩ ∧
            (testAfterH direction value reply before client).snapshots =
              [⟨⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
                  RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
                  RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice,
                  client.ledger.transcript.length + client.history.observations.length⟩,
                some 2, some (rootedTestInfo direction),
                RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons⟩] ∧
            PublicRoutingFacts (controlRuntime ready.initial controlPrepared).setup.source.crypto
              (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
              client.ledger.ledger.transcript
              (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons) ∧
            ∃ owner : RegistrationNativeBeaconFrontend.Owner source,
              after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = beaconSeed := by
  obtain ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    application, client, before, reply, after, priorMember, testMember, started, reached, nonnull,
    serverRoot, beaconRoot, snapshots, observations, finalObservations, flag, fresh, test, actualSnapshot, routing, owner, found, privateSeed⟩ :=
    physical_prepared_rooted_test_supported (n := n) serverSeed beaconSeed root direction (stopFrom direction 2) value
  refine ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    client, before, reply, after, testMember, ?_, started, reached, nonnull,
    serverRoot, beaconRoot, snapshots, observations, finalObservations, flag, fresh, test, actualSnapshot, routing, owner, found, privateSeed⟩
  exact initialized_client_reads_supported ready direction _ after reply reached testMember

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rootedTestInfo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rootedTestInfo
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_test_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_test_snapshot
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_test_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_test_supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_reads_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_reads_supported

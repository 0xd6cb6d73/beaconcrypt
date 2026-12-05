-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPostReads
/-! The unchanged initialized adversary keeps the original Test answer, then executes its TWO actual final read attempts at the SAME reached state. -/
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
variable {n : Nat} {E I : Type} {base : OracleSpec I}

/-- Both final read notes preserve every other field of the actual client. -/
noncomputable def postReadClient (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit) :
    StateG CellService.Handle source Unit :=
  {client with history := (RegistrationNativePlatformPublicAdapterLiveDisclosure.note
    (.identity (identity direction)) (roleIdentityH cfg direction before)
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.sendChain (sender direction))
        (some (.chain (RawCtxFreshChainCut.concreteChain (controlWord 0)))) client.history))}

/-- This is the exact original initialized Test followed by the original two-read suffix; the Test answer is retained. -/
theorem initialized_client_after_test
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) :
    let cfg := controlRuntime ready.initial controlPrepared
    handleClient cfg 0 controlTarget ⟨0, 0⟩ () ready (controlAdversary direction) =
    (do
      let actual ← handleClient cfg 0 controlTarget ⟨0, 0⟩ () ready
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary direction (wirePosition direction))
      let reads ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
          ready.initial.public.serverKeyId ⟨0, 0⟩ (some controlTarget.2.val))
        (wordH (initializedRuntime cfg ready.initial) 0 controlTarget)) (postReads direction)).run actual.2
      pure (actual.1, reads.2)) := by
  dsimp only
  unfold handleClient controlAdversary
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]

/-- A same-result original Test support member extends through the two concrete read callbacks without a read-success premise. -/
theorem initialized_client_reads_supported
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (reply : Option RawCtxSourceSend.Encrypted)
    (started : SenderAt direction 3 before)
    (prior : (reply, (client, before)) ∈ support (simulateQ
      (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source
        (controlWorld direction) (stopFrom direction 2) + CellService.coins)
      (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary direction 3#u64)))) :
    (reply, (postReadClient (controlRuntime ready.initial controlPrepared) direction client before,
      ((maskNativeH before.1.1, before.1.2), before.2))) ∈ support (simulateQ
      (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source
        (controlWorld direction) (stopFrom direction 2) + CellService.coins)
      (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
        (controlAdversary direction))) := by
  rw [initialized_client_after_test, simulateQ_bind, mem_support_bind_iff]
  refine ⟨(reply, (client, before)), ?_, ?_⟩
  · cases direction <;> exact prior
  · rw [simulateQ_bind]
    have same : initializedRuntime (controlRuntime ready.initial controlPrepared) ready.initial =
        controlRuntime ready.initial controlPrepared := rfl
    rw [same]
    rw [client_post_reads_run (controlRuntime ready.initial controlPrepared) direction 0 controlTarget ready.initial.public.serverKeyId ⟨0, 0⟩
      (some controlTarget.2.val) client before started]
    simp only [pure_bind, simulateQ_pure, mem_support_pure_iff]
    rfl


/-- Exact chronological positions include both read attempts, and all non-history client fields are retained. -/
theorem post_read_client_fields (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit) :
    (postReadClient cfg direction client before).ledger = client.ledger ∧
    (postReadClient cfg direction client before).roots = client.roots ∧
    (postReadClient cfg direction client before).snapshots = client.snapshots ∧
    (postReadClient cfg direction client before).flag = client.flag ∧
    (postReadClient cfg direction client before).history.position = client.history.position + 2 ∧
    (postReadClient cfg direction client before).history.observations = client.history.observations ++
      [(client.history.position, .sendChain (sender direction),
          some (.chain (RawCtxFreshChainCut.concreteChain (controlWord 0)))),
       (client.history.position + 1, .identity (identity direction), roleIdentityH cfg direction before)] := by
  simp only [postReadClient, RegistrationNativePlatformPublicAdapterLiveDisclosure.note,
    Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append, and_self]

/-- The SAME physical packet, OWN Ready and ONE Prepared support the entire original control client including its two final reads. -/
theorem physical_prepared_read_client_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
            client.snapshots = [] ∧ client.history.observations = [] ∧
            (testAfterH direction value reply before client).history.observations = [] ∧
            (testAfterH direction value reply before client).flag = false ∧
            (testAfterH direction value reply before client).ledger.ledger.fresh = [] ∧
            (testAfterH direction value reply before client).ledger.ledger.test =
              some ⟨decide (value = (1 : Fin 2)),
                RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, 1⟩ ∧
            ∃ owner : RegistrationNativeBeaconFrontend.Owner source,
              after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = beaconSeed := by
  obtain ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    application, client, before, reply, after, priorMember, testMember, started, reached, nonnull,
    snapshots, observations, finalObservations, flag, fresh, test, owner, found, privateSeed⟩ :=
    physical_prepared_registered_test_supported (n := n) serverSeed beaconSeed root direction (stopFrom direction 2) value
  refine ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    client, before, reply, after, testMember, ?_, started, reached, nonnull,
    snapshots, observations, finalObservations, flag, fresh, test, owner, found, privateSeed⟩
  exact initialized_client_reads_supported ready direction _ after reply reached testMember

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.postReadClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.postReadClient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initialized_client_after_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initialized_client_after_test
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initialized_client_reads_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initialized_client_reads_supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_client_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_client_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_read_client_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_read_client_supported

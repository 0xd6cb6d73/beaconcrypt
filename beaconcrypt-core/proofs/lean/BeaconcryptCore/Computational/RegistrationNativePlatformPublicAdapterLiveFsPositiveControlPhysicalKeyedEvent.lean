-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootedSelection
/-! The same original physical Test/read outcome internally derives its public selection and complete keyed event. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Witness StructFresh SingleTest)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)
variable {n : Nat}

/-- The SAME actual routing fields supply the original public root-bearing lookup for either sender role. -/
theorem public_routing_rooted_link (crypto : Pqxdh.Crypto)
    (transcript : List PqxdhDeploymentInterface.Entry) (roster : Roster)
    (direction : Direction) (clock : Nat)
    (facts : PublicRoutingFacts crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      transcript roster) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link crypto transcript
      ⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice, clock⟩
      (some ((rootedTestInfo direction).kind, (rootedTestInfo direction).root,
        (rootedTestInfo direction).session)) roster = some ⟨0, 0, 0, 0⟩ := by
  have linked := public_routing_link crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    transcript roster direction facts
  have ownerSession := public_routing_owner_session crypto
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    transcript roster facts
  cases direction <;>
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link,
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle,
      rootedTestInfo, ownerSession, Option.bind_eq_bind, Option.bind_some] using linked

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

/-- ONE original physical packet, its OWN Ready and ONE Prepared support the actual complete control client with its original public selection and complete root/BOTH-lineage/target-key event, with no proposition premise. -/
theorem physical_prepared_keyed_event_supported
    (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (direction : Direction) (winning : Bool) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = controlWord 0 ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧
          ∃ (reply : Option RawCtxSourceSend.Encrypted) (client : StateG CellService.Handle source Unit)
            (after : StateH n source Unit Unit),
            (reply, (client, after)) ∈ support (simulateQ
              (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source
                (controlWorld direction) (stopFrom direction 2) + CellService.coins)
              (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
                (controlAdversary direction))) ∧
            reply ≠ none ∧
            selectionH (controlRuntime ready.initial controlPrepared).setup.source.crypto controlBudget
              (reply, client.ledger) client = some (rootedSelection direction) ∧
            SingleTest client.ledger ∧ (∀ witness : Witness controlBudget, StructFresh witness client.history) ∧
            (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] client.history).map
              RawCtxSelectedQueryTrace.rootVector = [controlWord 0, controlWord 0] ∧
            CellService.eventK fixed (controlWorld direction)
              (fun point => okAt (controlRuntime ready.initial controlPrepared).setup.source.crypto
                  controlBudget (fun _ => true) (fun _ => false) controlTarget controlIndex winning point &&
                decide (tposAt (controlRuntime ready.initial controlPrepared).setup.source.crypto
                  controlBudget controlTarget controlIndex point = some (direction, 2)))
              (spanAt (controlRuntime ready.initial controlPrepared).setup.source.crypto controlBudget controlTarget controlIndex)
              (candsAt controlBudget controlTarget controlIndex)
              (tposAt (controlRuntime ready.initial controlPrepared).setup.source.crypto controlBudget controlTarget controlIndex)
              (reply, (client, after)) = true := by
  obtain ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    prior, before, reply, after, fullMember, nonnull, candidates, fresh, single, flag, noFresh,
    tested, snapshot, routing⟩ := physical_prepared_rooted_read_fields_supported (n := n) direction (0 : Fin 2)
  let cfg := controlRuntime ready.initial controlPrepared
  let finalClient := postReadClient cfg direction (testAfterH direction (0 : Fin 2) reply before prior) after
  let finalH := ((maskNativeH after.1.1, after.1.2), after.2)
  have linked := public_routing_rooted_link cfg.setup.source.crypto finalClient.ledger.ledger.transcript
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons)
    direction (prior.ledger.transcript.length + prior.history.observations.length) routing
  have selected := rooted_selection_of_link cfg.setup.source.crypto direction _ reply finalClient
    (prior.ledger.transcript.length + prior.history.observations.length)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons)
    snapshot tested linked
  have actualBit : finalClient.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some false := by
    rw [tested]
    rfl
  refine ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    reply, finalClient, finalH, fullMember, nonnull, selected, single, fresh, candidates, ?_⟩
  exact rooted_keyed_event cfg.setup.source.crypto fixed direction winning reply finalClient finalH
    selected single fresh flag actualBit candidates

end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_rooted_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_rooted_link
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_keyed_event_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_keyed_event_supported

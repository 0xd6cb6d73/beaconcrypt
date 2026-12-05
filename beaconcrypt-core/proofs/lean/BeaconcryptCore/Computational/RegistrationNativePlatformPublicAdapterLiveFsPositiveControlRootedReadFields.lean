-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootedTest
/-! Exact final two-read values, structural freshness and original admitted-Test count. -/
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

open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Witness StructFresh SingleTest)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (known recordValues)
variable {E I : Type} {base : OracleSpec I}

/-- The actual stored Server seed and current public Beacon owner supply the original sender-role identity reply. -/
theorem role_identity_zero (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (before : StateH n source Unit Unit)
    (serverSeed : cfg.created.seed = controlWord 0)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : before.1.1.beacons[0]? = some owner) (beaconSeed : owner.identitySeed = controlWord 0) :
    roleIdentityH cfg direction before = some (.identity (controlWord 0)) := by
  cases direction with
  | serverToBeacon => simp only [roleIdentityH, serverSeed]
  | beaconToServer => simp only [roleIdentityH, found, Option.map_some, beaconSeed]

/-- Both actual original read addresses are structurally allowed for every private witness; all returned bytes are still checked separately. -/
theorem post_read_struct_fresh (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (empty : client.history.observations = []) {budget : PqxdhDeploymentInterface.Budget}
    (witness : Witness budget) :
    StructFresh witness (postReadClient cfg direction client before).history := by
  cases direction <;>
    simp [StructFresh, RegistrationNativePlatformPublicAdapterLiveFsEvents.Allowed,
      postReadClient, RegistrationNativePlatformPublicAdapterLiveDisclosure.note, empty, sender, identity]

/-- The final candidates include BOTH actual replies with their original order and duplicate zero bytes. -/
theorem post_read_zero_known (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (empty : client.history.observations = [])
    (actualIdentity : roleIdentityH cfg direction before = some (.identity (controlWord 0))) :
    known [] (postReadClient cfg direction client before).history =
      [RawCtxFreshChainCut.concreteChain (controlWord 0), RawCtxFreshChainCut.concreteChain (controlWord 0)] := by
  simp [known, postReadClient, RegistrationNativePlatformPublicAdapterLiveDisclosure.note,
    empty, actualIdentity, recordValues, PqxdhRootTableInitialization.rootArray, RawCtxFreshChainCut.concreteChain]

/-- The unchanged final-read suffix retains the original admitted-Test counter, independently of its returned ciphertext. -/
theorem post_read_single_test (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (value : Fin 2)
    (tested : client.ledger.ledger.test = some ⟨decide (value = (1 : Fin 2)),
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, 1⟩) :
    SingleTest (postReadClient cfg direction client before).ledger := by
  simp only [SingleTest, postReadClient, tested, Option.map_some]

/-- The same actual two read replies supply exactly the original complete candidate list. -/
theorem post_read_zero_candidates (cfg : Runtime n source Unit Unit E base)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
    (empty : client.history.observations = [])
    (actualIdentity : roleIdentityH cfg direction before = some (.identity (controlWord 0))) :
    (known [] (postReadClient cfg direction client before).history).map RawCtxSelectedQueryTrace.rootVector =
      [controlWord 0, controlWord 0] := by
  rw [post_read_zero_known cfg direction client before empty actualIdentity]
  simp only [List.map_cons, List.map_nil, RawCtxSelectedQueryTrace.rootVector_concrete]

/-- ONE original physical packet, its OWN Ready and ONE Prepared support the complete rooted Test/two-read result with actual byte candidates and original structural freshness/count. -/
theorem physical_prepared_rooted_read_fields_supported
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (value : Fin 2) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = controlWord 0 ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧
          ∃ (client : StateG CellService.Handle source Unit) (before : StateH n source Unit Unit)
            (reply : Option RawCtxSourceSend.Encrypted) (after : StateH n source Unit Unit),
            (reply, (postReadClient (controlRuntime ready.initial controlPrepared) direction
                (testAfterH direction value reply before client) after,
                ((maskNativeH after.1.1, after.1.2), after.2))) ∈ support (simulateQ
              (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source
                (controlWorld direction) (stopFrom direction 2) + CellService.coins)
              (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
                (controlAdversary direction))) ∧
            reply ≠ none ∧
            (known [] (postReadClient (controlRuntime ready.initial controlPrepared) direction
              (testAfterH direction value reply before client) after).history).map RawCtxSelectedQueryTrace.rootVector =
              [controlWord 0, controlWord 0] ∧
            (∀ witness : Witness controlBudget, StructFresh witness
              (postReadClient (controlRuntime ready.initial controlPrepared) direction
                (testAfterH direction value reply before client) after).history) ∧
            SingleTest (postReadClient (controlRuntime ready.initial controlPrepared) direction
              (testAfterH direction value reply before client) after).ledger ∧
            (postReadClient (controlRuntime ready.initial controlPrepared) direction
              (testAfterH direction value reply before client) after).flag = false ∧
            (postReadClient (controlRuntime ready.initial controlPrepared) direction
              (testAfterH direction value reply before client) after).ledger.ledger.fresh = [] ∧
            (postReadClient (controlRuntime ready.initial controlPrepared) direction
              (testAfterH direction value reply before client) after).ledger.ledger.test =
              some ⟨decide (value = (1 : Fin 2)),
                RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, 1⟩ ∧
            (postReadClient (controlRuntime ready.initial controlPrepared) direction
              (testAfterH direction value reply before client) after).snapshots =
              [⟨⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
                  RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
                  RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice,
                  client.ledger.transcript.length + client.history.observations.length⟩,
                some 2, some (rootedTestInfo direction),
                RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons⟩] ∧
            PublicRoutingFacts (controlRuntime ready.initial controlPrepared).setup.source.crypto
              (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
              (postReadClient (controlRuntime ready.initial controlPrepared) direction
                (testAfterH direction value reply before client) after).ledger.ledger.transcript
              (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons) := by
  obtain ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    client, before, reply, after, testMember, fullMember, started, reached, nonnull,
    serverRoot, beaconRoot, snapshots, observations, finalObservations, flag, fresh, test, actualSnapshot,
    routing, owner, found, privateSeed⟩ :=
      physical_prepared_rooted_reads_supported (n := n) (controlWord 0) (controlWord 0) (controlWord 1) direction value
  have actualIdentity := role_identity_zero (controlRuntime ready.initial controlPrepared) direction after
    seed owner found privateSeed
  refine ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    client, before, reply, after, fullMember, nonnull,
    post_read_zero_candidates _ direction _ after finalObservations actualIdentity,
    (fun witness => post_read_struct_fresh _ direction _ after finalObservations witness),
    post_read_single_test _ direction _ after value test, ?_, ?_, ?_, ?_, ?_⟩
  · exact flag
  · exact fresh
  · exact test
  · exact actualSnapshot
  · change PublicRoutingFacts _ _
      (client.ledger.ledger.transcript ++
        [(⟨.inr (.test (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction)
          (TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice)
          (TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice)), reply⟩ :
            RegistrationNativeInterface.Entry).erase]) _
    exact public_routing_append _ _ _ _ _ routing

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.role_identity_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.role_identity_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_struct_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_struct_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_zero_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_zero_known
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_single_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_single_test
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_zero_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_read_zero_candidates
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_read_fields_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_read_fields_supported

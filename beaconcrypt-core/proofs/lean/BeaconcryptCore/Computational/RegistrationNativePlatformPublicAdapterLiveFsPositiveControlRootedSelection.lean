-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootedReadFields
/-! Original public selection and complete keyed event at the SAME locally identified rooted outcome. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Witness StructFresh SingleTest)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness (Selection)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)

/-- The selected coordinates retain the original first parsed accept, first created KEM and actual sender role at depth two. -/
def rootedSelection (direction : Direction) : Selection controlBudget CellService.Handle :=
  ⟨⟨controlTarget, direction, ⟨2, by decide⟩⟩, 0, [0], (rootedTestInfo direction).kind, .root⟩

/-- The original public selector returns the same root-bearing snapshot when its actual transcript/roster lookup is supplied. These lookup facts remain a local physical-prefix obligation. -/
theorem rooted_selection_of_link (crypto : Pqxdh.Crypto) (direction : Direction) (bit : Bool)
    (reply : Option RawCtxSourceSend.Encrypted) (client : StateG CellService.Handle source Unit)
    (clock : Nat) (roster : Roster)
    (snapshot : client.snapshots =
      [⟨⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice, clock⟩,
        some 2, some (rootedTestInfo direction), roster⟩])
    (tested : client.ledger.ledger.test = some ⟨bit,
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, 1⟩)
    (linked : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.link crypto
      client.ledger.ledger.transcript
      ⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice, clock⟩
      (some ((rootedTestInfo direction).kind, (rootedTestInfo direction).root,
        (rootedTestInfo direction).session)) roster = some ⟨0, 0, 0, 0⟩) :
    selectionH crypto controlBudget (reply, client.ledger) client = some (rootedSelection direction) := by
  simp only [selectionH, snapshot, List.head?_cons, Option.bind_some,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view, Option.map_some, linked]
  cases direction <;>
    simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select,
      tested, rootedTestInfo, rootedSelection, controlBudget, controlTarget,
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle,
      RegistrationNativePlatformPublicAdapterLiveFsWitness.direction,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound,
      PqxdhDeploymentInterface.Budget.sends, PqxdhDeploymentInterface.Budget.capacity]

/-- The exact original public gate retains filter, SingleTest, session, structural freshness, winning-bit, root-constructor and stopped-read checks. -/
theorem rooted_okAt (crypto : Pqxdh.Crypto) (direction : Direction) (winning : Bool)
    (reply : Option RawCtxSourceSend.Encrypted) (client : StateG CellService.Handle source Unit)
    (before : StateH n source Unit Unit)
    (selected : selectionH crypto controlBudget (reply, client.ledger) client = some (rootedSelection direction))
    (single : SingleTest client.ledger)
    (fresh : ∀ witness : Witness controlBudget, StructFresh witness client.history)
    (flag : client.flag = false)
    (bit : client.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some false) :
    okAt crypto controlBudget (fun _ => true) (fun _ => false) controlTarget controlIndex winning
      (reply, (client, before)) = true := by
  have gate : publicGate controlBudget (fun _ => true) (fun _ => false) controlTarget winning
      (reply, client.ledger) client.history (rootedSelection direction) = true := by
    apply decide_eq_true
    exact ⟨rfl, single, rfl, fresh _, fun _ => bit⟩
  simp only [okAt, selected]
  rw [gate, flag]
  simp [rootedSelection]

/-- The same original public selection fixes the exact target position and both directional spans. -/
theorem rooted_selectors (crypto : Pqxdh.Crypto) (direction : Direction)
    (reply : Option RawCtxSourceSend.Encrypted) (client : StateG CellService.Handle source Unit)
    (before : StateH n source Unit Unit)
    (selected : selectionH crypto controlBudget (reply, client.ledger) client = some (rootedSelection direction)) :
    tposAt crypto controlBudget controlTarget controlIndex (reply, (client, before)) = some (direction, 2) ∧
    ∀ other, spanAt crypto controlBudget controlTarget controlIndex other (reply, (client, before)) =
      directionSpan direction 2 other := by
  simp [tposAt, spanAt, selected, rootedSelection]

/-- With the SAME original public gate and candidates, the complete keyed event retains root, BOTH lineage prefixes and the target message-key exclusion. -/
theorem rooted_keyed_event (crypto : Pqxdh.Crypto) (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (direction : Direction) (winning : Bool)
    (reply : Option RawCtxSourceSend.Encrypted) (client : StateG CellService.Handle source Unit)
    (before : StateH n source Unit Unit)
    (selected : selectionH crypto controlBudget (reply, client.ledger) client = some (rootedSelection direction))
    (single : SingleTest client.ledger)
    (fresh : ∀ witness : Witness controlBudget, StructFresh witness client.history)
    (flag : client.flag = false)
    (bit : client.ledger.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some false)
    (candidates : (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] client.history).map
      RawCtxSelectedQueryTrace.rootVector = [controlWord 0, controlWord 0]) :
    CellService.eventK fixed (controlWorld direction)
      (fun point => okAt crypto controlBudget (fun _ => true) (fun _ => false) controlTarget controlIndex winning point &&
        decide (tposAt crypto controlBudget controlTarget controlIndex point = some (direction, 2)))
      (spanAt crypto controlBudget controlTarget controlIndex)
      (candsAt controlBudget controlTarget controlIndex)
      (tposAt crypto controlBudget controlTarget controlIndex) (reply, (client, before)) = true := by
  have gate := rooted_okAt crypto direction winning reply client before selected single fresh flag bit
  obtain ⟨position, spans⟩ := rooted_selectors crypto direction reply client before selected
  have actualCandidates : candsAt controlBudget controlTarget controlIndex (reply, (client, before)) =
      [controlWord 0, controlWord 0] := candidates
  have actual := controlWorld_keyed fixed direction
  simp only [CellService.eventK, CellService.event,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
    CellService.keyFree] at actual ⊢
  simpa only [gate, position, actualCandidates, spans, decide_true, Bool.true_and] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rootedSelection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rootedSelection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_selection_of_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_selection_of_link
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_okAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_okAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_selectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_selectors
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_keyed_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_keyed_event

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlConstructedFresh
/-! Positive eligible-run fallback for the original compiled handle experiment. Both directions use one actual initialized registration, a Test at depth two, a permitted later send-chain read and one sender-role identity read. The final supported outcome has full original freshness and the complete keyed event; the unchanged compiled experiment assigns positive probability to true. The primary actual-source recordGame endpoint remains the S-FIX7 follow-up. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Witness StructFresh SingleTest)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- The literal original probed compiled experiment has positive eligible mass in each direction, for either winning-bit convention. -/
theorem eligible_positive (direction : Direction) (winning : Bool) :
    0 < 𝒟[compiled direction winning] {true} :=
  compiled_positive direction winning

/-- One SAME physical packet/OWN Ready/ONE Prepared gives an actual supported nonempty run with full Fresh, SingleTest and the complete keyed event. -/
theorem honest_eligible_run {n : Nat}
    (direction : Direction) (winning : Bool) :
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
            RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh
              (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize
                (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
                (CellService.realize (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
                  (controlWorld direction)) (rootedSelection direction)) client.history ∧
            CellService.eventK (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source (controlWorld direction)
              (fun point => okAt (controlRuntime ready.initial controlPrepared).setup.source.crypto
                  controlBudget (fun _ => true) (fun _ => false) controlTarget controlIndex winning point &&
                decide (tposAt (controlRuntime ready.initial controlPrepared).setup.source.crypto
                  controlBudget controlTarget controlIndex point = some (direction, 2)))
              (spanAt (controlRuntime ready.initial controlPrepared).setup.source.crypto controlBudget controlTarget controlIndex)
              (candsAt controlBudget controlTarget controlIndex)
              (tposAt (controlRuntime ready.initial controlPrepared).setup.source.crypto controlBudget controlTarget controlIndex)
              (reply, (client, after)) = true :=
  physical_prepared_fresh_keyed_event_supported direction winning

open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects M run)
open RegistrationNativePlatformPublicAdapterStore (Store)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request History Secret note read operation)

/-- A logical read retains the complete original source objects and both backend coordinates; only the actual disclosure history advances. -/
theorem read_state_preserved {n : Nat} {KemSK R P : Type}
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (request : Request) (before : Store n KemSK R (P × History source KemSK)) :
    run (operation view views request) before = pure
      (.ok (read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        before.backend.1, before.backend.2.1,
        note request (read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) before.backend.2.2) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosure.read_step view views request before

/-- Repetition preserves the same actual reply and records both chronological positions, including a rejected reply. -/
theorem repeated_reads_preserve {KemSK R : Type}
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (request : Request) (objects : Objects R) (history : History source KemSK) :
    (note request (read view views request objects)
      (note request (read view views request objects) history)).observations =
        history.observations ++ [(history.position, request, read view views request objects),
          (history.position + 1, request, read view views request objects)] :=
  RegistrationNativePlatformPublicAdapterLiveDisclosure.repeat_reply view views request objects history

/-- A rejected read retains every prior byte-freshness obligation and remains in history. -/
theorem rejected_reads_preserve {KemSK : Type} (blocked prior : List ratchet.RatchetChain)
    (history : History source KemSK) (request : Request) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh blocked prior
      (note request none history) ↔
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh blocked prior history :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rejected_fresh blocked prior history request

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.eligible_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.eligible_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.honest_eligible_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.honest_eligible_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.read_state_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.read_state_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.repeated_reads_preserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.repeated_reads_preserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rejected_reads_preserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rejected_reads_preserve

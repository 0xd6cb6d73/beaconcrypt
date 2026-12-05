-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCompiledPositive
/-! Full byte freshness retains the original concrete blocker family and the same actual two-read history. -/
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

private theorem control_initializer :
    PqxdhServerAuthKeySchedule.initializer
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
      (controlWord 1) = controlWord 201 ++ controlWord 102 := by
  change PqxdhServerAuthKeySchedule.initializer
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.source controlHmac) (controlWord 1) = _
  rw [PqxdhServerAuthKeySchedule.initializer_eq
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct controlHmac)]
  rfl

private theorem control_production (value : PqxdhSecretInputKdf.RootOutput) :
    RawCtxFullPreimageTester.production
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source value =
    PqxdhFullSecretInputKdf.expandFull controlHmac .ratchet (PqxdhSecretInputKdf.extract controlHmac value.toList) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct controlHmac .ratchet value.toList

private theorem zero_ne_control (byte : UInt8) (nonzero : byte.toNat ≠ 0) :
    RawCtxFreshChainCut.concreteChain (controlWord 0) ≠ RawCtxFreshChainCut.concreteChain (controlWord byte) := by
  intro same
  have first := congrArg (fun chain : ratchet.RatchetChain =>
    ((RepresentationBridge.absChain chain).headD 0).toNat) same
  apply nonzero
  simpa [RepresentationBridge.absChain, RawCtxFreshChainCut.concreteChain,
    controlWord, PqxdhRefinement.absBytes] using first.symm

/-- Both actual zero-byte replies avoid every ORIGINAL root/lineage/key blocker at the chosen source root, role and nonfirst position. -/
theorem control_blocked_zero_fresh (direction : Direction) :
    RawCtxLiveLineage.FreshValues
      (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
        (rootedTestInfo direction).kind (RawCtxFreshChainCut.concreteChain (controlWord 1)) 2)
      [RawCtxFreshChainCut.concreteChain (controlWord 0), RawCtxFreshChainCut.concreteChain (controlWord 0)] := by
  intro value blocked present
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at present
  subst value
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.world_blocked] at blocked
  rcases blocked with key | root | ⟨other, earlier, bounded, chain⟩
  · cases direction <;>
      simp only [rootedTestInfo, RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.kindDirection,
        CellService.keyAt, CellService.ofRoot, control_initializer,
        RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt,
        RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.chainAt, List.getD_nil,
        control_production] at key
    · change RawCtxFreshChainCut.concreteChain (controlWord 0) =
        RawCtxFreshChainCut.concreteChain (controlWord 248) at key
      exact zero_ne_control 248 (by decide) key
    · change RawCtxFreshChainCut.concreteChain (controlWord 0) =
        RawCtxFreshChainCut.concreteChain (controlWord 91) at key
      exact zero_ne_control 91 (by decide) key
  · exact zero_ne_control 1 (by decide) root
  · cases direction <;> cases other <;>
      simp [rootedTestInfo, RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.kindDirection,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan] at bounded
    all_goals have small : earlier ≤ 2 := by omega
    all_goals interval_cases earlier <;>
      simp only [CellService.ofRoot, control_initializer,
        RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.chainAt, List.getD_nil,
        control_production] at chain
    all_goals first
      | change RawCtxFreshChainCut.concreteChain (controlWord 0) =
          RawCtxFreshChainCut.concreteChain (controlWord 102) at chain
        exact zero_ne_control 102 (by decide) chain
      | change RawCtxFreshChainCut.concreteChain (controlWord 0) =
          RawCtxFreshChainCut.concreteChain (controlWord 201) at chain
        exact zero_ne_control 201 (by decide) chain
      | change RawCtxFreshChainCut.concreteChain (controlWord 0) =
          RawCtxFreshChainCut.concreteChain (controlWord 203) at chain
        exact zero_ne_control 203 (by decide) chain
      | change RawCtxFreshChainCut.concreteChain (controlWord 0) =
          RawCtxFreshChainCut.concreteChain (controlWord 46) at chain
        exact zero_ne_control 46 (by decide) chain
      | change RawCtxFreshChainCut.concreteChain (controlWord 0) =
          RawCtxFreshChainCut.concreteChain (controlWord 48) at chain
        exact zero_ne_control 48 (by decide) chain
      | change RawCtxFreshChainCut.concreteChain (controlWord 0) =
          RawCtxFreshChainCut.concreteChain (controlWord 147) at chain
        exact zero_ne_control 147 (by decide) chain

/-- The actual two observed zero values give full original byte freshness, including both chain prefixes and the selected message key. -/
theorem constructed_history_fresh {KemSK : Type} (direction : Direction)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
    (structural : ∀ witness : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness controlBudget,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.StructFresh witness history)
    (candidates : (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] history).map
      RawCtxSelectedQueryTrace.rootVector = [controlWord 0, controlWord 0]) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
        (CellService.realize
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
          (controlWorld direction)) (rootedSelection direction)) history := by
  have injective : Function.Injective RawCtxSelectedQueryTrace.rootVector := by
    intro left right same
    apply RepresentationBridge.absChain_injective
    exact congrArg (fun word : PqxdhSecretInputKdf.RootOutput => word.toList) same
  have known : RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] history =
      [RawCtxFreshChainCut.concreteChain (controlWord 0), RawCtxFreshChainCut.concreteChain (controlWord 0)] := by
    apply (List.map_injective_iff.mpr injective)
    simpa only [List.map_cons, List.map_nil, RawCtxSelectedQueryTrace.rootVector_concrete] using candidates
  refine ⟨structural _, ?_⟩
  change RawCtxLiveLineage.FreshValues
    (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
      (rootedTestInfo direction).kind (RawCtxFreshChainCut.concreteChain (controlWord 1)) 2)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] history)
  rw [known]
  exact control_blocked_zero_fresh direction

/-- One actual physical/OWN Ready/ONE Prepared supported execution jointly has full Fresh, SingleTest, original selection and the complete keyed event. -/
theorem physical_prepared_fresh_keyed_event_supported {n : Nat}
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
              (reply, (client, after)) = true := by
  obtain ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    reply, client, after, member, nonnull, selected, single, structural, candidates, event⟩ :=
    physical_prepared_keyed_event_supported (n := n)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac).source
      direction winning
  exact ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    reply, client, after, member, nonnull, selected, single, structural, candidates,
    constructed_history_fresh direction client.history structural candidates, event⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_blocked_zero_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_blocked_zero_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.constructed_history_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.constructed_history_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_fresh_keyed_event_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_fresh_keyed_event_supported

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlTestRun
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

/-- The original initialized control adversary is its SAME actual warmup prefix followed by its ONE actual conditional Test at the reached full state. -/
theorem original_test_after_registered_warmup
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) :
    let cfg := controlRuntime ready.initial controlPrepared
    handleClient cfg 0 controlTarget ⟨0, 0⟩ () ready
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary direction 3#u64) =
    (do
      let prior ← handleClient cfg 0 controlTarget ⟨0, 0⟩ () ready
        (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P)
          (registeredWarmupClient direction 3#u64 publication))
      match prior.1 with
      | none => pure (none, prior.2)
      | some _ => (testClientH cfg 0 controlTarget ready.initial.public.serverKeyId ⟨0, 0⟩ (some controlTarget.2.val)
          (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction)
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice).run prior.2) := by
  dsimp only
  unfold handleClient RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary
  rw [original_client_after_warmup]
  simp only [simulateQ_bind, StateT.run_bind]
  rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed_split]
  congr 1
  funext prior
  cases prior.1 <;> simp only [simulateQ_pure, StateT.run_pure]
  let query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain :=
    .inr (.test (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction)
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice)
  let handler := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
      (controlRuntime ready.initial controlPrepared).setup.source.crypto ready.initial.public.serverKeyId
      ⟨0, 0⟩ (some controlTarget.2.val))
    (wordH (initializedRuntime (controlRuntime ready.initial controlPrepared) ready.initial) 0 controlTarget)
  calc
    _ = (simulateQ handler (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed
        (source := source) (KemSK := Unit) .P query)).run prior.2 := by
      exact congrArg (fun (work : OracleComp
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := Unit) .P)
        (Option RawCtxSourceSend.Encrypted)) => (simulateQ handler work).run prior.2)
          (simulateQ_spec_query (impl := RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed
            (source := source) (KemSK := Unit) .P) query)
    _ = _ := by
      exact congrArg (fun (work : StateT (StateG CellService.Handle source Unit × StateH n source Unit Unit)
        (OracleComp CellSpec) (Option RawCtxSourceSend.Encrypted)) => work.run prior.2)
          (simulateQ_spec_query (impl := handler) (.inl query))

/-- ONE original physical packet, its OWN Ready and ONE original Prepared support the full unchanged registration/warmup/ONE-Test client at the same complete states. -/
theorem physical_prepared_registered_test_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
    application, client, before, priorMember, started, position, observations, snapshots, flag, untested, fresh,
    owner, found, privateSeed⟩ :=
      physical_prepared_registered_warmup_supported (n := n) serverSeed beaconSeed root direction stop
  obtain ⟨actual, testMember, nonnull, reached, beacons, front, roots, parsed, provider, cache⟩ :=
    control_first_test_supported ready.initial controlPrepared (controlWorld direction) stop 0 controlTarget
      ready.initial.public.serverKeyId ⟨0, 0⟩ (some controlTarget.2.val) direction value client before started untested
  obtain ⟨test, keepFresh, keepRoots, nextPosition, keepObservations, keepFlag⟩ :=
    test_after_fields direction value actual.1 before client
  refine ⟨physical, sampled, ready, returned, seed, empty, prepared, preparedSupport, samePrepared,
    application, client, before, actual.1, actual.2, priorMember, ?_, started, reached, nonnull,
    snapshots, observations, keepObservations.trans observations, keepFlag.trans flag,
    keepFresh.trans fresh, test, owner, ?_, privateSeed⟩
  · rw [original_test_after_registered_warmup, simulateQ_bind, mem_support_bind_iff]
    refine ⟨(some application, (client, before)), priorMember, ?_⟩
    exact testMember
  · rw [beacons]
    exact found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.original_test_after_registered_warmup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.original_test_after_registered_warmup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_test_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_test_supported

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlControlWarmup
/-! The same original physical registration prefix and reached client/H state support its unchanged pre-Test warmup. -/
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

/-- This is the literal ordinary registration/Finish and conditional warmup prefix of the original TestSchedule client. -/
noncomputable def registeredWarmupClient
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : U64)
    (publication : RegistrationNativeExperiment.Public) :
    OracleComp (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P) (Option Pqxdh.Bytes) := do
  let finished ← RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519)
    publication.mldsaPublic publication.serverKeyId
  match finished with
  | none => pure none
  | some application => do
      let _ ← RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position
      pure (some application)

/-- Factoring that exact prefix retains the original conditional refusal and ONE actual original Test query. -/
theorem original_client_after_warmup
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : U64)
    (publication : RegistrationNativeExperiment.Public) :
    RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction position publication =
      (do
        let finished ← simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.modeEmbed .P)
          (registeredWarmupClient direction position publication)
        match finished with
        | none => pure none
        | some _ => RegistrationNativePlatformPublicAdapterRecordReachabilityTest.test direction) := by
  simp only [RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client, registeredWarmupClient,
    simulateQ_bind, bind_assoc]
  congr 1
  funext finished
  cases finished <;> simp only [simulateQ_pure, simulateQ_bind, pure_bind, bind_assoc]

private theorem finish_then_supported {S : Type}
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
theorem physical_prepared_registered_warmup_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
            ∃ owner : RegistrationNativeBeaconFrontend.Owner source,
              after.1.1.beacons[0]? = some owner ∧ owner.identitySeed = beaconSeed := by
  obtain ⟨physical, physicalMember, ready, returned, initialSeed, empty, prepared, preparedMember, preparedEq,
      application, client, after, prefixMember, history, snapshots, flag, test, fresh, server,
      owner, shell, found, savedSeed, installed⟩ :=
    physical_prepared_registered_routed_kernels_supported (n := n) serverSeed beaconSeed root direction stop
  let cfg := controlRuntime ready.initial controlPrepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  let handler := ordinaryClientH cfg 0 controlTarget ready.initial.public.serverKeyId ⟨0, 0⟩ (some 0)
  obtain ⟨warmed, warmMember, atDepth, beacons, front, roots, parsed, provider, cache,
      clientRoots, newSnapshots, position, observations, newFlag, newTest, newFresh, nonnull⟩ :=
    control_original_warmup_supported ready.initial controlPrepared (controlWorld direction) stop
      0 controlTarget ready.initial.public.serverKeyId ⟨0, 0⟩ (some 0) direction client after
      server owner shell found installed
  have first : (some application, (client, after)) ∈ support (simulateQ cells
      ((simulateQ handler
        (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
          (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
          ready.initial.public.mldsaPublic ready.initial.public.serverKeyId)).run
        (initialClientH, cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())))) := by
    rw [control_handle_ordinary_run] at prefixMember
    exact prefixMember
  have joined := finish_then_supported cells handler
    (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
      ready.initial.public.mldsaPublic ready.initial.public.serverKeyId)
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction 3#u64)
    (initialClientH, cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ()))
    (client, after) application warmed first warmMember
  refine ⟨physical, physicalMember, ready, returned, initialSeed, empty, prepared, preparedMember, preparedEq,
    application, warmed.2.1, warmed.2.2, ?_, atDepth, ?_, ?_, newSnapshots.trans snapshots,
    newFlag.trans flag, newTest.trans test, newFresh.trans fresh, owner, ?_, savedSeed⟩
  · rw [control_handle_ordinary_run]
    exact joined
  · simpa only [history] using position
  · exact observations.trans (congrArg (fun value => value.observations) history)
  · rw [beacons]
    exact found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registeredWarmupClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registeredWarmupClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.original_client_after_warmup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.original_client_after_warmup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_warmup_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_warmup_supported

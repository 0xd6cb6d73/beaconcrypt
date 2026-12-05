-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPublicRegistration
/-! The same physical registration client reaches its exact private bookkeeping before the original warm-up and Test. All original five callbacks tick history and record the native ledger; no read, snapshot, Test, fresh entry or sticky flag is fabricated or erased. -/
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
section General
variable {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- An ordinary callback without a scope retains every private disclosure/snapshot/Test field and increments only its history clock, while recording the original ledger entry. -/
theorem ordinary_after_bookkeeping
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (reply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command))
    (observations : List (Option CellService.Handle)) (beforeH : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) :
    let after := ordinaryAfterH command reply observations beforeH client
    after.snapshots = client.snapshots ∧ after.history = RegistrationNativePlatformPublicAdapterLiveDisclosure.tick client.history ∧
      after.flag = client.flag ∧ after.ledger.ledger.test = client.ledger.ledger.test ∧
      after.ledger.ledger.fresh = client.ledger.ledger.fresh := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end General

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

/-- The SAME actual public registration prefix supports the complete initialized client with its literal five-clock/no-read/no-Test bookkeeping. -/
theorem registered_client_bookkeeping
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (registered : RegisteredPrefixSupports ready.initial direction stop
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
      client.ledger.ledger.test = none ∧ client.ledger.ledger.fresh = [] := by
  rcases registered with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed,
    responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral,
    preparation, authenticated, newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter,
    rawFields, ad, completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster,
    finished, finishReply, installed, allFlags, rawFinished, c1, c2, c3, c4, c5,
    c1eq, c2eq, c3eq, c4eq, responseFits, c5eq, fullSupport⟩
  refine ⟨TranscriptAuthParts.absSlice descriptor.application, c5,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH finished.1.1.2 finished.1.2 finished.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [control_handle_ordinary_run]
    exact fullSupport
  all_goals rw [c5eq, c4eq, c3eq, c2eq, c1eq]
  all_goals rfl

/-- ONE original physical packet, its OWN Ready and ONE original Prepared support the unchanged complete registration client before any warm-up, Test or disclosure. -/
theorem physical_prepared_registered_client_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
            client.ledger.ledger.test = none ∧ client.ledger.ledger.fresh = [] := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_public_registered_supported (n := n) serverSeed beaconSeed root direction stop
  exact ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared,
    registered_client_bookkeeping ready direction stop beaconSeed root actualPrefix⟩

end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_after_bookkeeping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_after_bookkeeping

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_client_bookkeeping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_client_bookkeeping

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_client_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_registered_client_supported

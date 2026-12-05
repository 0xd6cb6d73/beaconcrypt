-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlReadClient
/-! The actual client root table uses the consumed token at Build and the actual last present callback at Finish. These local equations do not invent a Finish observation. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual one-live-token prefix supplies the selected token root to the PRE-Build view. -/
theorem selected_token_view
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK)
    (sessions : before.1.1.server.sessions = [some ready])
    (selected : before.1.1.roots ready.reference = .root) :
    (viewH (maskNativeH before.1.1)).tokens 0 = some .root := by
  change ((before.1.1.server.sessions[0]?).join.map fun ready => before.1.1.roots ready.reference) = _
  rw [sessions]
  exact congrArg some selected

/-- Successful Build stores the SAME consumed token root and the actual returned peer identifier and session. -/
theorem build_client_root (before : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) (response : PqxdhServerRegistrationPublication.Response)
    (selected : (viewH (maskNativeH before.1.1)).tokens 0 = some .root) :
    (ordinaryAfterH (.build 0 none) (some response) [] before client).roots =
      Function.update client.roots (.serverPeer response.keyId) (some ⟨.server, .root, some 0⟩) := by
  change RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build 0 (some response)
    ((viewH (maskNativeH before.1.1)).tokens 0) client.roots = _
  rw [selected]
  rfl

/-- Successful Finish stores its actual last observed handle and preserves the earlier Server entry. -/
theorem finish_client_roots (before : StateH n source P KemSK)
    (client : StateG CellService.Handle source KemSK) (raw : Slice U8) (application : Pqxdh.Bytes)
    (observations : List (Option CellService.Handle)) :
    (ordinaryAfterH (.finish 0 raw) (some application) observations before client).roots (.beacon 0) =
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last observations).map
        fun handle => ⟨.beacon, handle, none⟩) ∧
    (ordinaryAfterH (.finish 0 raw) (some application) observations before client).roots (.serverPeer 1#u64) =
      client.roots (.serverPeer 1#u64) := by
  change (Function.update client.roots (.beacon 0)
    ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last observations).map
      fun handle => ⟨.beacon, handle, none⟩)) (.beacon 0) = _ ∧ _
  exact ⟨by rfl, by rfl⟩


/-- The real successful Build and Finish client updates retain both role entries, with the Beacon value still tied to its actual last callback. -/
theorem registration_client_roots
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (after built : StateH n source P KemSK) (client : StateG CellService.Handle source KemSK)
    (bytes application : Pqxdh.Bytes) (raw : Slice U8) (observations : List (Option CellService.Handle))
    (sessions : after.1.1.server.sessions = [some ready])
    (selected : after.1.1.roots ready.reference = .root) :
    let builtClient := ordinaryAfterH (.build 0 none)
      (some (⟨bytes, 1#u64⟩ : PqxdhServerRegistrationPublication.Response)) [] after client
    let finishedClient := ordinaryAfterH (.finish 0 raw) (some application) observations built builtClient
    finishedClient.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
      finishedClient.roots (.beacon 0) =
        ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last observations).map
          fun handle => ⟨.beacon, handle, none⟩) := by
  dsimp only
  obtain ⟨beacon, server⟩ := finish_client_roots built
    (ordinaryAfterH (.build 0 none) (some (⟨bytes, 1#u64⟩ : PqxdhServerRegistrationPublication.Response)) [] after client)
    raw application observations
  refine ⟨?_, beacon⟩
  rw [server, build_client_root after client _ (selected_token_view ready after sessions selected)]
  rfl

/-- A snapshot keeps the same actual client-table entry at the exact pre-send depth; this local law does not choose its root value. -/
theorem test_snapshot_origin_eq
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (value : Fin 2)
    (reply : Option RawCtxSourceSend.Encrypted)
    (before : StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit Unit)
    (client : StateG CellService.Handle RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source Unit)
    (info : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info CellService.Handle)
    (started : SenderAt direction 2 before) (empty : client.snapshots = [])
    (selected : client.roots
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction)) = some info) :
    (testAfterH direction value reply before client).snapshots =
      [⟨⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
          RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice,
          client.ledger.transcript.length + client.history.observations.length⟩,
        some 2, some info,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons⟩] := by
  rw [test_snapshot_at_two direction value reply before client started, empty, selected]
  rfl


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
local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source

/-- The SAME actual registration witness derives its Server client origin and retains the actual Finish observation selector for Beacon0. -/
theorem registered_prefix_root_tables
    (ready : AdapterServerConstructorInitialized.Ready n Unit Unit controlSource)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (seed rootValue : PqxdhSecretInputKdf.RootOutput)
    (registered : RegisteredPrefixSupports ready.initial direction stop
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
      ready.initial.public.mldsaPublic ready.initial.public.serverKeyId seed rootValue initialClientH) :
    ∃ (application : Pqxdh.Bytes) (client : StateG CellService.Handle controlSource Unit)
      (after : StateH n controlSource Unit Unit) (observations : List (Option CellService.Handle)),
      (some application, (client, after)) ∈ support (simulateQ
        (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
        (handleClient (controlRuntime ready.initial controlPrepared) 0 controlTarget ⟨0, 0⟩ () ready
          (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.embed .P)
            (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
              (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519)
              publication.mldsaPublic publication.serverKeyId)))) ∧
      client.roots (.serverPeer 1#u64) = some ⟨.server, .root, some 0⟩ ∧
      client.roots (.beacon 0) =
        ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last observations).map
          fun handle => ⟨.beacon, handle, none⟩) := by
  rcases registered with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, part1⟩
  rcases part1 with ⟨created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, part2⟩
  rcases part2 with ⟨vacant, response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, part3⟩
  rcases part3 with ⟨phase, currentMetadata, currentSeed, responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated, newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter, rawFields, part4⟩
  rcases part4 with ⟨ad, completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster, finished, finishReply, installed, allFlags, rawFinished, c1, c2, c3, c4, part5⟩
  rcases part5 with ⟨c5, c1eq, c2eq, c3eq, c4eq, responseFits, c5eq, fullSupport⟩
  have tables := registration_client_roots token acceptedAfter builtAfter c3
    (TranscriptAuthParts.absSlice response) (TranscriptAuthParts.absSlice descriptor.application)
    (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice response) responseFits)
    finished.2.1 sessions rooted
  refine ⟨TranscriptAuthParts.absSlice descriptor.application, c5,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH finished.1.1.2 finished.1.2 finished.2.2,
    finished.2.1, ?_, ?_⟩
  · rw [control_handle_ordinary_run]
    exact fullSupport
  · rw [c5eq, c4eq]
    exact tables


end Control


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.selected_token_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.selected_token_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_client_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_client_root
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_client_roots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registration_client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registration_client_roots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_snapshot_origin_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_snapshot_origin_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_prefix_root_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.registered_prefix_root_tables

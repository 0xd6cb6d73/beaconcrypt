-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalPrefix
/-! The same complete physical prefix derives its actual physical InitSent readiness from Create and Bundle and retains it through the selected Server, Build, Beacon preparation and original driver. Original supported packets, private draws and full reached states stay linked. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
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
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)

/-- One complete original prefix retains the same actual physical ready slot alongside all selected-root, packet, owner and reached-state witnesses. -/
def PhysicalRootPreparedPrefixSupports
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput) : Prop :=
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source (controlWorld direction) stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  ∃ createdAfter bytes published packet keys ready after,
    ∃ fits : (TranscriptAuthParts.absSlice bytes).length ≤ Usize.max,
    ((some before.1.1.beacons.length, []), createdAfter) ∈ support (simulateQ cells
      ((lowH cfg 0 before.1.1.parsedAccepts (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) ∧
    ((some (TranscriptAuthParts.absSlice bytes), []), published) ∈ support (simulateQ cells
      ((lowH cfg 0 createdAfter.1.1.parsedAccepts (.inl (.inr (.bundle before.1.1.beacons.length)))).run createdAfter)) ∧
    creationView published = (0, none) ∧
    RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice bytes) = some packet ∧
    PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) =
      some (cfg.setup.joint.publicKeys seed).ed25519 ∧
    PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
    (TranscriptAuthParts.absSlice bytes).length = 1490 ∧
    ((.ok (some 0), [some .root]), after) ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge true cfg.reserveRegistration 0 packet).run published)) ∧
    ((some 0, [some .root]), after) ∈ support (simulateQ cells
      ((lowH cfg 0 published.1.1.parsedAccepts (.inl (.inr (.accept
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice bytes) fits))))).run published)) ∧
    after.1.1.server.sessions = [some ready] ∧ ready.agreement.binding.server_pin = before.1.1.server.pin ∧
    after.1.1.roots ready.reference = .root ∧
    RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TokenReceipt
      ([], published) ([some .root], after) 0 ∧ InvW cfg.setup.hmac after ∧
    ready.agreement.pending.server_binding = before.1.1.server.pin.binding ∧
    ControlPacketCandidateReady initial controlPrepared (cfg.setup.joint.publicKeys seed).ed25519 keys ready ∧
    after.1.1.server.pin = before.1.1.server.pin ∧ after.1.1.server.control = before.1.1.server.control ∧
    ∃ selected, (projW cfg.setup.source root after).1.1.1.server.world.world.1.server = some selected ∧
      (∀ key, selected.records.server.peers key = none) ∧
      ∃ (response : alloc.vec.Vec U8) (built : StateH n source Unit Unit)
        (descriptor : RegistrationBoundKeySchedule.PublicInitial),
        descriptor.candidate = completionCandidate after.1.1.server.control 1#u64 ready.agreement.pending after.1.1.server.pin.binding ∧
        descriptor.application = RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload ∧
        descriptor.binding.server_pin = after.1.1.server.pin ∧
        BuildResponseFields cfg.setup.source root descriptor response built ∧
        (.ok (some (1#u64, response)), built) ∈ support (simulateQ cells
          ((buildH cfg.setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
            cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
            0 (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)).run after)) ∧
        ((some (⟨TranscriptAuthParts.absSlice response, 1#u64⟩ : PqxdhServerRegistrationPublication.Response), []), built) ∈
          support (simulateQ cells ((lowH cfg 0 after.1.1.parsedAccepts (.inl (.inr (.build 0 none)))).run after)) ∧
        built.1.1.server.sessions = [none] ∧ built.1.1.server.control = ⟨1#u64⟩ ∧
        built.1.1.server.pin = after.1.1.server.pin ∧
        ∃ (owner current : RegistrationNativeBeaconFrontend.Owner source)
          (beaconPending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
          createdAfter.1.1.beacons[before.1.1.beacons.length]? = some owner ∧
          built.1.1.beacons[before.1.1.beacons.length]? = some current ∧
          current.phase = .initSent beaconPending oneTime ∧
          RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner ∧ current.identitySeed = seed ∧
          ∃ (view : registration.SignedResponseView) (scalar : PqxdhJointGapDh.ScalarBytes),
            RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
              (TranscriptAuthParts.absSlice response) = some (RegistrationNativeWire.responsePacket view) ∧
            let responsePacket := RegistrationNativeWire.responsePacket view
            let localBefore := (((maskNativeH built.1.1).beacons, envPartH (maskNativeH built.1.1).server.world),
              ([], ((maskNativeH built.1.1, built.1.2), built.2)))
            ∃ (digest : CtxRomAuth.CtxDigest) (preparedResult : PreparedResult)
              (state : agreement.AgreementState) (result : EntryResult),
              responsePacket.public.ephemeral_key = PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) ∧
              preparedResult ∈ support (simulateQ cells
                ((((prepareFinishH cfg.setup before.1.1.beacons.length (some responsePacket)).run localBefore.1.1).run localBefore.1.2).run localBefore.2)) ∧
              preparedResult.1.1.1 = .authenticated current oneTime (RegistrationResponseExecutor.acceptedResponse beaconPending responsePacket digest) ∧
              agreement.AgreementState.new (.Beacon beaconPending.control (RegistrationResponseExecutor.completedBinding beaconPending digest) responsePacket.public responsePacket.application) = .ok state ∧
              state.input = .Beacon beaconPending.control (RegistrationResponseExecutor.completedBinding beaconPending digest) responsePacket.public responsePacket.application ∧
              result ∈ support (simulateQ cells
                ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge true current oneTime 0)
                  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
                    (RegistrationResponseExecutor.acceptedResponse beaconPending responsePacket digest))).run preparedResult.1.1.2).run preparedResult.1.2).run preparedResult.2)) ∧
              BeaconCandidateResult (beaconTailState current oneTime responsePacket.public .First
                {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := responsePacket.public.identity_key})
                beaconPending.control (RegistrationResponseExecutor.completedBinding beaconPending digest) responsePacket.public responsePacket.application RegistrationNativeSecretWord.Word.atom result.1.1.1 ∧
              ∃ completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon,
                result.1.1.1 = .ok (.completed RegistrationNativeSecretWord.Word.atom (.beacon completed)) ∧
                completed.reference = ready.reference ∧ InvW cfg.setup.hmac result.2.2 ∧ result.2.2.1.1.roots completed.reference = .root ∧
                (physicalRosterH result.2.2)[current.worldOwner]? = some (.inactive .initSent)

/-- The same actual complete selected prefix internally derives physical readiness from its own Create allocation and Bundle transition, with every later roster frame supplied by the real supported calls. -/
theorem physical_root_prepared_prefix_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (supported : SelectedRootPreparedPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    PhysicalRootPreparedPrefixSupports initial direction stop edPin mlPin keyId seed root := by
  rcases supported with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed,
    responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral,
    preparation, authenticated, newState, input, entrySupported, beaconResult, completed, returned, sameReference, reached⟩
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  have publicationReady := control_publication_physical_ready initial controlPrepared cells 0
    before.1.1.parsedAccepts createdAfter.1.1.parsedAccepts edPin mlPin keyId before createdAfter published
    (TranscriptAuthParts.absSlice bytes) owner created bundled ownerFound
  have builtReady := accept_build_physical_ready cfg (controlWorld direction) stop 0 0 packet true
    (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
    published acceptedAfter builtAfter (.ok (some 0), [some .root]) (.ok (some (1#u64, response)))
    owner currentOwner publicationReady.2 currentMetadata accepted built
  let localBefore := (((maskNativeH builtAfter.1.1).beacons, envPartH (maskNativeH builtAfter.1.1).server.world),
    (([] : List (Option CellService.Handle)), ((maskNativeH builtAfter.1.1, builtAfter.1.2), builtAfter.2)))
  have maskedReady : (physicalRosterH localBefore.2.2)[currentOwner.worldOwner]? = some (.inactive .initSent) := by
    rw [physical_roster_mask]
    exact builtReady
  have physical := prepared_driver_physical_ready cells cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    true before.1.1.beacons.length 0 currentOwner beaconPending oneTime (RegistrationNativeWire.responsePacket responseView)
    localBefore.1.1 localBefore.1.2 localBefore.2 preparedResult
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
      (RegistrationResponseExecutor.acceptedResponse beaconPending (RegistrationNativeWire.responsePacket responseView) digest))
    entryResult builtFound phase maskedReady preparation entrySupported
  exact ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled, creation,
    decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending,
    candidateMetadata, afterPin, afterControl, selected, found, vacant, response, builtAfter, descriptor, candidate,
    app, descriptorPin, responseFields, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner,
    beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed, responseView, storedScalar,
    responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated,
    newState, input, entrySupported, beaconResult, completed, returned, sameReference, reached.1, reached.2, physical⟩

/-- One original physical startup/own Ready/one Prepared supplies the same selected root at actual Beacon completion, with no proposition premise or extra query/draw. -/
theorem physical_prepared_beacon_ready_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ PhysicalRootPreparedPrefixSupports ready.initial direction stop
            ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
            ready.initial.state.server.pin.binding.identity_key_id beaconSeed root := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_beacon_selected_root_supported (n := n) serverSeed beaconSeed root direction stop
  exact ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared,
    physical_root_prepared_prefix_supported ready.initial direction stop
      ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
      ready.initial.state.server.pin.binding.identity_key_id beaconSeed root actualPrefix⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.PhysicalRootPreparedPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.PhysicalRootPreparedPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_root_prepared_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_root_prepared_prefix_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_beacon_ready_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_beacon_ready_supported

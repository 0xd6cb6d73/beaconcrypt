-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCachedOpeningFrame
/-! The same cached response and original saved private fields give equal actual Server and Beacon root requests. The completed reference and cached commitment receipt remain attached to one full supported prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- Actual selected-token metadata and the same cached publication retain the original pre-clear root input and generated scalar. -/
theorem cached_response_original_root_fields
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (current : pqxdh.ServerState) (next : U64) (binding : pqxdh.ServerBinding)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source Unit Unit)
    (metadata : ControlPacketCandidateReady initial prepared identity keys ready)
    (candidateEq : descriptor.candidate = completionCandidate current next ready.agreement.pending binding)
    (response : BuildCommitmentFields descriptor bytes after) :
    let cfg := controlRuntime initial prepared
    ∃ (view : registration.SignedResponseView) (registration : pqxdh.VerifiedInitKex)
      (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : pqxdh.PendingServerRegistration),
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket view) ∧
      PqxdhHeadlineBridges.typedVerified registration = (identity, keys) ∧
      ready.agreement.pending = {candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
          candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
          ready.agreement.binding⟩ RegistrationNativeSecretWord.Word.atom ∧
      candidate.server_binding = ready.agreement.binding.server_pin.binding ∧
      view.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray cfg.challenge ∧
      view.ephemeral_key = PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) ∧
      absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          initial.created.seed registration.beacon_prekey_public_key))
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          scalar registration.beacon_identity_public_key))
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          scalar registration.beacon_prekey_public_key))
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          scalar registration.beacon_one_time_public_key))
        (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) ∧
      view.identity_key = binding.identity_public_key := by
  obtain ⟨registration, parsed, state, scalar, _bound, candidate, pending, reference, _admitted, fields⟩ := metadata
  obtain ⟨record, header, completed, digest, view, _state, _material, _sequence, _plaintext, _encoding,
    _prefixed, _associated, _sender, _headerBytes, completedCandidate, _binding, _frame, _cached, publication, decoded⟩ := response
  obtain ⟨identityField, ephemeralField, cipherField, _keyField, _bodyField⟩ := publication
  refine ⟨view, registration, scalar, candidate, decoded, parsed, pending, reference, fields.1, ?_, ?_, fields.2.2.2.2, ?_⟩
  · rw [cipherField, completedCandidate, candidateEq]
    exact (congrArg (fun value => value.kem_ciphertext) pending).trans fields.2.2.1
  · rw [ephemeralField, completedCandidate, candidateEq]
    exact (congrArg (fun value => value.ephemeral_public_key) pending).trans fields.2.1
  · rw [identityField, completedCandidate, candidateEq]
    rfl

open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)

/-- The original same-prefix support retains an actual completed Beacon reference equal to its own Server token reference, alongside every original reached state and response. -/
def CachedRootMatchedPrefixSupports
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
        BuildCommitmentFields descriptor response built ∧
        BuildAdReceipt ready.agreement.binding descriptor built ∧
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
              BuildCommitmentFields descriptor response result.2.2 ∧
              BuildAdReceipt ready.agreement.binding descriptor result.2.2 ∧
              ∃ completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon,
                result.1.1.1 = .ok (.completed RegistrationNativeSecretWord.Word.atom (.beacon completed)) ∧
                completed.reference = ready.reference ∧ InvW cfg.setup.hmac result.2.2 ∧
                  result.2.2.1.1.roots completed.reference = .root


/-- Local same-prefix composition derives equal original root inputs and the very same completed reference. The saved-seed pin identity is supplied internally by the physical Ready theorem below. -/
theorem cached_root_matched_prefix_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (pinIdentity : initial.state.server.pin.binding.identity_public_key =
      PqxdhRootTableInitialization.rootArray ((controlRuntime initial controlPrepared).setup.dh.publicKey initial.created.seed))
    (supported : CachedPreparedMetadataPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    CachedRootMatchedPrefixSupports initial direction stop edPin mlPin keyId seed root := by
  rcases supported with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed,
    responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral,
    preparation, authenticated, newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter⟩
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  have tuple := control_prefix_current_tuple initial controlPrepared direction stop root 0 createdAfter.1.1.parsedAccepts
    before.1.1.beacons.length createdAfter published acceptedAfter builtAfter (TranscriptAuthParts.absSlice bytes) packet true
    (.ok (some 0), [some .root]) 0 (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
    (.ok (some (1#u64, response))) currentOwner beaconPending oneTime builtFound phase keys decoded tupleRead bundled accepted built
  have prekey := control_current_owner_prekey_public initial cells 0 before.1.1.parsedAccepts edPin mlPin keyId
    (some before.1.1.beacons.length, []) createdAfter owner currentOwner created ownerFound currentMetadata
  obtain ⟨actualView, registration, scalar, serverCandidate, actualDecoded, parsed, serverPending, serverReference,
    serverBinding, ciphertext, ephemeral, serverInput, identityField⟩ := cached_response_original_root_fields initial controlPrepared
      (cfg.setup.joint.publicKeys seed).ed25519 keys token acceptedAfter.1.1.server.control 1#u64
      acceptedAfter.1.1.server.pin.binding descriptor response builtAfter candidateMetadata candidate responseFields
  have packets := Option.some.inj (actualDecoded.symm.trans responseDecoded)
  have actualEphemeral : (RegistrationNativeWire.responsePacket responseView).public.ephemeral_key =
      PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) :=
    (congrArg (fun value => value.public.ephemeral_key) packets).symm.trans ephemeral
  have matched : PqxdhHeadlineBridges.typedVerified registration =
      ((cfg.setup.joint.publicKeys currentOwner.identitySeed).ed25519,
        ⟨PqxdhPhase2InputBytes.word currentOwner.prekeyPublic,
          PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey oneTime)), currentOwner.kemPublic⟩) := by
    rw [currentSeed, ← tuple]
    exact parsed
  have responseIdentity : (RegistrationNativeWire.responsePacket responseView).public.identity_key =
      PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey initial.created.seed) := by
    rw [(congrArg (fun value => value.public.identity_key) packets).symm.trans identityField, afterPin]
    exact pinIdentity
  have beaconWitness := beaconResult
  obtain ⟨beaconCandidate, completed, _admitted, _beaconBinding, _assigned, beaconInput⟩ := beaconWitness
  have sameInput := control_candidate_inputs_match initial controlPrepared currentOwner oneTime registration scalar
    serverCandidate beaconCandidate state (RegistrationNativeWire.responsePacket responseView).public
    matched prekey serverInput responseIdentity actualEphemeral beaconInput
  have sameKey := (root_key_message_same_input serverCandidate beaconCandidate token.agreement.binding
    (RegistrationResponseExecutor.completedBinding beaconPending digest)
    (RegistrationNativeWire.responsePacket responseView).application .atom
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero sameInput).1
  have reference : RegistrationNativePlatformPublicAdapterArchivalRootReference.key
      (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending
        ⟨.Beacon beaconCandidate (RegistrationResponseExecutor.completedBinding beaconPending digest)
          (RegistrationNativeWire.responsePacket responseView).application⟩ RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) .atom = token.reference :=
    sameKey.symm.trans serverReference.symm
  have roster : some token ∈ acceptedAfter.1.1.server.sessions := by rw [sessions]; simp
  have prepareKnown := build_prepare_selected_root_known cfg cells 0 before.1.1.beacons.length
    (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
    (some (RegistrationNativeWire.responsePacket responseView)) token acceptedAfter builtAfter
    (.ok (some (1#u64, response))) preparedResult valid roster rooted built preparation
  have reached := beacon_entry_selected_root cfg 0 true currentOwner oneTime
    (RegistrationResponseExecutor.acceptedResponse beaconPending (RegistrationNativeWire.responsePacket responseView) digest)
    preparedResult.1.1.2 preparedResult.1.2 preparedResult.2 entryResult cells token.reference _
    prepareKnown.1 prepareKnown.2 completed reference entrySupported
  refine ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled, creation,
    decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending,
    candidateMetadata, afterPin, afterControl, selected, found, vacant, response, builtAfter, descriptor, candidate,
    app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner,
    beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed, responseView, storedScalar,
    responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated,
    newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter, ?_⟩
  exact ⟨_, completed, reference, reached⟩


section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- One original Physical packet, its own Ready and one original Prepared retain equal actual Server/Beacon root references on the same complete supported publication/preparation/Entry path, with no proposition premise. -/
theorem physical_prepared_cached_root_matched_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ CachedRootMatchedPrefixSupports ready.initial direction stop
            ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
            ready.initial.state.server.pin.binding.identity_key_id beaconSeed root := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_cached_beacon_entry_supported (n := n) serverSeed beaconSeed root direction stop
  have identity := control_ready_pin_identity physical ready returned
  refine ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, ?_⟩
  exact cached_root_matched_prefix_supported ready.initial direction stop
    ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
    ready.initial.state.server.pin.binding.identity_key_id beaconSeed root identity actualPrefix

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_response_original_root_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_response_original_root_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.CachedRootMatchedPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.CachedRootMatchedPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_root_matched_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_root_matched_prefix_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_cached_root_matched_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_cached_root_matched_supported

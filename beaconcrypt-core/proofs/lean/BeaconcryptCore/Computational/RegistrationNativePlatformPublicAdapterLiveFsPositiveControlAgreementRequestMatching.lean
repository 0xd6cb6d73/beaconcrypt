-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlAgreementFieldMatching
/-! Exact root-request correspondence retains the actual pre-clear Server and Beacon candidates. Equal original ordered inputs give the same literal root label, opaque-word key and family coordinate; no equality of private scalars, hash outputs or distinct symbolic constructors is inferred. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (request key)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- The literal root request depends on the retained original input and the fixed domain, so equal actual input bytes retain the same full typed request across the two candidate constructors. -/
theorem root_request_same_input (server : pqxdh.PendingServerRegistration)
    (beacon : pqxdh.BeaconRegistrationCandidate) (serverBinding : session.RegistrationBinding) (beaconBinding : session.CompletedRegistrationBinding)
    (ciphertext : Slice U8)
    (same : absBytes server.root_key_input.bytes = absBytes beacon.root_key_input.bytes) :
    request ⟨.Server server serverBinding⟩ = request ⟨.Beacon beacon beaconBinding ciphertext⟩ := by
  have sameInput : server.root_key_input.bytes = beacon.root_key_input.bytes := by
    apply Subtype.ext
    exact (absBytes_inj_iff _ _).mp same
  simp only [request, KeyAgreement.candidateInput, sameInput]

/-- The exact same original input and opaque word retain the same actual suffix-adjusted private root key and correlated-family message; public metadata and constructor tags are not inverted. -/
theorem root_key_message_same_input (server : pqxdh.PendingServerRegistration)
    (beacon : pqxdh.BeaconRegistrationCandidate) (serverBinding : session.RegistrationBinding) (beaconBinding : session.CompletedRegistrationBinding)
    (ciphertext : Slice U8) (word : Word) (suffix : Array U8 32#usize)
    (same : absBytes server.root_key_input.bytes = absBytes beacon.root_key_input.bytes) :
    let left := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending ⟨.Server server serverBinding⟩ suffix
    let right := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending ⟨.Beacon beacon beaconBinding ciphertext⟩ suffix
    key left word = key right word ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message (request left) =
        RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message (request right) := by
  dsimp only
  have replaced : absBytes (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace server.root_key_input.bytes suffix) =
      absBytes (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace beacon.root_key_input.bytes suffix) := by
    rw [RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes,
      RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_bytes, same]
  have equalRequest := root_request_same_input
    {server with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace server.root_key_input.bytes suffix⟩}
    {beacon with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace beacon.root_key_input.bytes suffix⟩}
    serverBinding beaconBinding ciphertext replaced
  exact ⟨congrArg (fun actual => RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key actual word) equalRequest,
    congrArg RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message equalRequest⟩

/-- The actual parsed Init tuple, stored private scalars, response ephemeral and same saved Server seed equate the two original ordered pre-clear candidate inputs, retaining their identical KEM tail. -/
theorem control_candidate_inputs_match
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (registration : pqxdh.VerifiedInitKex) (scalar : PqxdhJointGapDh.ScalarBytes)
    (server : pqxdh.PendingServerRegistration) (beacon : pqxdh.BeaconRegistrationCandidate)
    (state : agreement.AgreementState) (response : agreement.ResponsePublic)
    (matched : PqxdhHeadlineBridges.typedVerified registration =
      (((controlRuntime initial prepared).setup.joint.publicKeys owner.identitySeed).ed25519,
        ⟨PqxdhPhase2InputBytes.word owner.prekeyPublic,
          PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray ((controlRuntime initial prepared).setup.dh.publicKey oneTime)), owner.kemPublic⟩))
    (prekey : owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((controlRuntime initial prepared).setup.dh.publicKey owner.prekeyScalar))
    (serverInput : absBytes server.root_key_input.bytes = Pqxdh.pqxdhIKM
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord initial.created.seed registration.beacon_prekey_public_key))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord scalar registration.beacon_identity_public_key))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord scalar registration.beacon_prekey_public_key))
      (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord scalar registration.beacon_one_time_public_key))
      (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero))
    (identity : response.identity_key = PqxdhRootTableInitialization.rootArray ((controlRuntime initial prepared).setup.dh.publicKey initial.created.seed))
    (ephemeral : response.ephemeral_key = PqxdhRootTableInitialization.rootArray ((controlRuntime initial prepared).setup.dh.publicKey scalar))
    (beaconInput : (let tail : agreement.AgreementState := beaconTailState owner oneTime response .First ({RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := response.identity_key});
        absBytes beacon.root_key_input.bytes = Pqxdh.pqxdhIKM
          (absBytes tail.dh1.bytes) (absBytes tail.dh2.bytes) (absBytes tail.dh3.bytes)
          (absBytes tail.dh4.bytes) (absBytes tail.kem.bytes))) :
    absBytes server.root_key_input.bytes = absBytes beacon.root_key_input.bytes := by
  rw [serverInput, beaconInput]
  simp only [beaconTailState, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, identity, ephemeral]
  exact control_verified_ordered_root_input initial prepared owner oneTime registration initial.created.seed scalar
    (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) matched prekey


open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)

/-- The original same-prefix support retains an actual completed Beacon reference equal to its own Server token reference, alongside every original reached state and response. -/
def RootMatchedPreparedPrefixSupports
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
                completed.reference = ready.reference


/-- Local same-prefix composition derives equal original root inputs and the very same completed reference. The saved-seed pin identity is supplied internally by the physical Ready theorem below. -/
theorem root_matched_prepared_prefix_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (pinIdentity : initial.state.server.pin.binding.identity_public_key =
      PqxdhRootTableInitialization.rootArray ((controlRuntime initial controlPrepared).setup.dh.publicKey initial.created.seed))
    (supported : PreparedMetadataSeededOwnerBuiltPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    RootMatchedPreparedPrefixSupports initial direction stop edPin mlPin keyId seed root := by
  rcases supported with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed,
    responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral,
    preparation, authenticated, newState, input, entrySupported, beaconResult⟩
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
    serverBinding, ciphertext, ephemeral, serverInput⟩ := control_response_original_root_fields initial controlPrepared
      (cfg.setup.joint.publicKeys seed).ed25519 keys token acceptedAfter.1.1.server.control 1#u64
      acceptedAfter.1.1.server.pin.binding root descriptor response builtAfter candidateMetadata candidate responseFields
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
  obtain ⟨readView, readDecoded, identityField, _ephemeralField, _cipherField, _keyField, _length⟩ :=
    build_response_readback cfg.setup.source root descriptor response builtAfter responseFields
  have readPackets := Option.some.inj (readDecoded.symm.trans responseDecoded)
  have actualIdentity : (RegistrationNativeWire.responsePacket responseView).public.identity_key =
      descriptor.candidate.server_identity_public_key :=
    (congrArg (fun value => value.public.identity_key) readPackets).symm.trans identityField
  have descriptorIdentity : descriptor.candidate.server_identity_public_key =
      PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey initial.created.seed) := by
    rw [candidate]
    change acceptedAfter.1.1.server.pin.binding.identity_public_key = _
    rw [afterPin]
    exact pinIdentity
  have responseIdentity := actualIdentity.trans descriptorIdentity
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
  refine ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled, creation,
    decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending,
    candidateMetadata, afterPin, afterControl, selected, found, vacant, response, builtAfter, descriptor, candidate,
    app, descriptorPin, responseFields, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner,
    beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed, responseView, storedScalar,
    responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated,
    newState, input, entrySupported, beaconResult, ?_⟩
  exact ⟨_, completed, reference⟩


section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- One original Physical packet, its own Ready and one original Prepared retain equal actual Server/Beacon root references on the same complete supported publication/preparation/Entry path, with no proposition premise. -/
theorem physical_prepared_root_matched_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ RootMatchedPreparedPrefixSupports ready.initial direction stop
            ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
            ready.initial.state.server.pin.binding.identity_key_id beaconSeed root := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_pinned_beacon_entry_supported (n := n) serverSeed beaconSeed root direction stop
  have identity := control_ready_pin_identity physical ready returned
  refine ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, ?_⟩
  exact root_matched_prepared_prefix_supported ready.initial direction stop
    ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
    ready.initial.state.server.pin.binding.identity_key_id beaconSeed root identity actualPrefix

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_request_same_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_request_same_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_key_message_same_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_key_message_same_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_candidate_inputs_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_candidate_inputs_match

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RootMatchedPreparedPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RootMatchedPreparedPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_matched_prepared_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_matched_prepared_prefix_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_root_matched_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_root_matched_supported

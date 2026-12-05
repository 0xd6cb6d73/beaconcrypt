-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCachedSeededPrefix
/-! The same cached Build response supplies the saved-owner preparation and original Beacon Entry. Both actual authentication hashes and the complete adaptive driver retain that exact commitment receipt at their reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat}

/-- The same response publication fixes the actual challenge, generated ephemeral key and expected identity without any inverse. -/
theorem control_cached_matching_response_fields
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (current : pqxdh.ServerState) (next : U64) (binding : pqxdh.ServerBinding)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source Unit Unit) (pending : registration.BeaconPending)
    (metadata : ControlPacketCandidateReady initial prepared identity keys ready)
    (candidate : descriptor.candidate = completionCandidate current next ready.agreement.pending binding)
    (response : BuildCommitmentFields descriptor bytes after)
    (expected : pending.control.expected_server_binding = binding) :
    let cfg := controlRuntime initial prepared
    ∃ (view : registration.SignedResponseView) (scalar : PqxdhJointGapDh.ScalarBytes),
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket view) ∧
      (RegistrationNativeWire.responsePacket view).public.identity_key = pending.control.expected_server_binding.identity_public_key ∧
      (RegistrationNativeWire.responsePacket view).public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray cfg.challenge ∧
      (RegistrationNativeWire.responsePacket view).public.ephemeral_key = PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) := by
  obtain ⟨ciphertext, scalar, ephemeral⟩ := control_packet_candidate_ready_cipher initial prepared identity keys ready metadata
  obtain ⟨record, header, completed, digest, view, _state, _material, _sequence, _plaintext, _encoding,
    _prefixed, _associated, _sender, _headerBytes, completedCandidate, _binding, _frame, _cached, fields, decoded⟩ := response
  obtain ⟨identityField, ephemeralField, cipherField, _keyField, _bodyField⟩ := fields
  refine ⟨view, scalar, decoded, ?_, ?_, ?_⟩
  · change view.identity_key = pending.control.expected_server_binding.identity_public_key
    rw [identityField, completedCandidate, candidate, expected]
    rfl
  · change view.kem_cipher_text = _
    rw [cipherField, completedCandidate, candidate]
    exact ciphertext
  · change view.ephemeral_key = _
    rw [ephemeralField, completedCandidate, candidate]
    exact ephemeral

local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)

/-- The same concrete raw prefix and returned response supply every local preparation/Entry gate internally; only the supplied pin's equality to its selected Server binding remains for the physical caller's original pin query. -/
theorem control_cached_prefix_response_entry_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (root : PqxdhSecretInputKdf.RootOutput) (index parsedCreate parsedBundle : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (createdReply : Option Nat × List (Option CellService.Handle))
    (createdAfter published accepted built : StateH n source Unit Unit) (bytes : Pqxdh.Bytes)
    (packet : registration.InitPacket) (exposed : Bool)
    (acceptReply : RustM (Option Nat) × List (Option CellService.Handle))
    (token : Nat) (application : Option (Slice U8)) (buildReply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (original current : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ownerMetadata : RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata original)
    (phase : current.phase = .initSent pending oneTime)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (serverControl : pqxdh.ServerState) (next : U64) (binding : pqxdh.ServerBinding)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial) (responseBytes : alloc.vec.Vec U8)
    (metadata : ControlPacketCandidateReady initial controlPrepared identity keys ready)
    (candidate : descriptor.candidate = completionCandidate serverControl next ready.agreement.pending binding)
    (response : BuildCommitmentFields descriptor responseBytes built)
    (adReceipt : BuildAdReceipt ready.agreement.binding descriptor built)
    (pin : (⟨edPin, keyId⟩ : pqxdh.ServerBinding) = binding) :
    let cfg := controlRuntime initial controlPrepared
    let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    (createdReply, createdAfter) ∈ support (simulateQ cells
      ((lowH cfg index parsedCreate (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) →
    ((some bytes, []), published) ∈ support (simulateQ cells
      ((lowH cfg index parsedBundle (.inl (.inr (.bundle before.1.1.beacons.length)))).run createdAfter)) →
    (acceptReply, accepted) ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run published)) →
    (buildReply, built) ∈ support (simulateQ cells
      ((buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
        token application).run accepted)) →
    createdAfter.1.1.beacons[before.1.1.beacons.length]? = some original →
    built.1.1.beacons[before.1.1.beacons.length]? = some current →
    ∃ (view : registration.SignedResponseView) (scalar : PqxdhJointGapDh.ScalarBytes),
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice responseBytes) = some (RegistrationNativeWire.responsePacket view) ∧
      let responsePacket := RegistrationNativeWire.responsePacket view
      let localBefore := (((maskNativeH built.1.1).beacons, envPartH (maskNativeH built.1.1).server.world),
        ([], ((maskNativeH built.1.1, built.1.2), built.2)))
      ∃ (digest : CtxRomAuth.CtxDigest) (preparedResult : PreparedResult)
        (state : agreement.AgreementState) (result : EntryResult),
        responsePacket.public.ephemeral_key = PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) ∧
        preparedResult ∈ support (simulateQ cells
          ((((prepareFinishH cfg.setup before.1.1.beacons.length (some responsePacket)).run localBefore.1.1).run localBefore.1.2).run localBefore.2)) ∧
        preparedResult.1.1.1 = .authenticated current oneTime (RegistrationResponseExecutor.acceptedResponse pending responsePacket digest) ∧
        agreement.AgreementState.new (.Beacon pending.control (RegistrationResponseExecutor.completedBinding pending digest) responsePacket.public responsePacket.application) = .ok state ∧
        state.input = .Beacon pending.control (RegistrationResponseExecutor.completedBinding pending digest) responsePacket.public responsePacket.application ∧
        result ∈ support (simulateQ cells
          ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed current oneTime index)
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
              (RegistrationResponseExecutor.acceptedResponse pending responsePacket digest))).run preparedResult.1.1.2).run preparedResult.1.2).run preparedResult.2)) ∧
        BeaconCandidateResult (beaconTailState current oneTime responsePacket.public .First
          {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := responsePacket.public.identity_key})
          pending.control (RegistrationResponseExecutor.completedBinding pending digest) responsePacket.public responsePacket.application RegistrationNativeSecretWord.Word.atom result.1.1.1 ∧
        BuildCommitmentFields descriptor responseBytes result.2.2 ∧
        BuildAdReceipt ready.agreement.binding descriptor result.2.2 := by
  dsimp only
  intro created bundled acceptSupported buildSupported originalFound currentFound
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  obtain ⟨coherent, expected⟩ := control_known_prefix_pending_fields initial controlPrepared direction stop root
    index parsedBundle before.1.1.beacons.length createdAfter published accepted built bytes packet exposed
    acceptReply token application buildReply current pending oneTime currentFound phase bundled acceptSupported buildSupported
  have fullPin := control_current_owner_pin initial cells index parsedCreate edPin mlPin keyId createdReply
    createdAfter original current created originalFound ownerMetadata
  have expectedBinding : pending.control.expected_server_binding = binding :=
    expected.trans ((congrArg (fun value => value.binding) fullPin).trans pin)
  obtain ⟨view, scalar, decoded, responseIdentity, challenge, ephemeral⟩ := control_cached_matching_response_fields initial controlPrepared
    identity keys ready serverControl next binding descriptor responseBytes built pending metadata candidate response expectedBinding
  have handle := control_current_owner_handle initial cells index parsedCreate edPin mlPin keyId createdReply
    createdAfter original current created originalFound ownerMetadata
  have row := control_built_selected_row initial (controlWorld direction) stop root index parsedCreate parsedBundle before.1.1.beacons.length
    edPin mlPin keyId createdReply createdAfter published (some bytes, []) packet exposed acceptReply accepted built token application buildReply
    created bundled acceptSupported buildSupported
  obtain ⟨digest, preparedResult, state, result, preparedSupport, authenticated, newState, input, entrySupport, fields⟩ :=
    control_prepare_entry_supported initial controlPrepared index before.1.1.beacons.length exposed current oneTime pending
      (RegistrationNativeWire.responsePacket view) (controlWorld direction) stop
      (((maskNativeH built.1.1).beacons, envPartH (maskNativeH built.1.1).server.world),
        ([], ((maskNativeH built.1.1, built.1.2), built.2))) currentFound phase coherent responseIdentity challenge
      handle (PqxdhHypothesisWitness.zeroKemKey, ()) row
  have growth := control_prepare_finish_shared_cache root (controlWorld direction) stop cfg.setup
    before.1.1.beacons.length current oneTime pending (RegistrationNativeWire.responsePacket view)
    (maskNativeH built.1.1).beacons (envPartH (maskNativeH built.1.1).server.world)
    ([], ((maskNativeH built.1.1, built.1.2), built.2)) preparedResult currentFound phase preparedSupport
  have kept := beacon_driver_program_shared_cache_frame cells cfg.setup cfg.selected cfg.pairs cfg.publicKey
    cfg.challenge exposed current oneTime index
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
      (RegistrationResponseExecutor.acceptedResponse pending (RegistrationNativeWire.responsePacket view) digest))
    preparedResult.1.1.2 preparedResult.1.2 preparedResult.2 result entrySupport
  have cache : sharedCacheH built ≤ sharedCacheH result.2.2 := by
    rw [kept]
    exact growth
  exact ⟨view, scalar, decoded, digest, preparedResult, state, result, ephemeral,
    preparedSupport, authenticated, newState, input, entrySupport, fields,
    build_commitment_fields_cache descriptor responseBytes built result.2.2 cache response,
    build_ad_receipt_cache ready.agreement.binding descriptor built result.2.2 cache adReceipt⟩

/-- The original complete publication prefix and its saved owner share one joint actual preparation/Entry witness, keeping every earlier callback and response descriptor. -/
def CachedPreparedMetadataPrefixSupports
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
              BuildAdReceipt ready.agreement.binding descriptor result.2.2


/-- Local composition retains the exact same prefix witnesses and derives every preparation/Entry gate from them; the pin equality is supplied by the same Ready in the physical wrapper below. -/
theorem cached_metadata_prefix_prepared_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (samePin : (⟨edPin, keyId⟩ : pqxdh.ServerBinding) = initial.state.server.pin.binding)
    (supported : CachedMetadataOwnerBuiltPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    CachedPreparedMetadataPrefixSupports initial direction stop edPin mlPin keyId seed root := by
  rcases supported with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed⟩
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  have pin : (⟨edPin, keyId⟩ : pqxdh.ServerBinding) = acceptedAfter.1.1.server.pin.binding := by
    rw [afterPin]
    exact samePin
  have beacon := control_cached_prefix_response_entry_supported initial direction stop root 0 before.1.1.parsedAccepts
    createdAfter.1.1.parsedAccepts edPin mlPin keyId (some before.1.1.beacons.length, []) createdAfter published acceptedAfter builtAfter
    (TranscriptAuthParts.absSlice bytes) packet true (.ok (some 0), [some .root]) 0
    (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) (.ok (some (1#u64, response)))
    owner currentOwner beaconPending oneTime currentMetadata phase (cfg.setup.joint.publicKeys seed).ed25519 keys token
    acceptedAfter.1.1.server.control 1#u64 acceptedAfter.1.1.server.pin.binding descriptor response candidateMetadata candidate responseFields adReceipt pin
    created bundled accepted built ownerFound builtFound
  exact ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled, creation,
    decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending,
    candidateMetadata, afterPin, afterControl, selected, found, vacant, response, builtAfter, descriptor, candidate,
    app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner,
    beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed, beacon⟩

section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler

/-- One original physical startup and one Prepared carry the same Ready's own pin, complete actual prefix, two-hash preparation and literal saved-owner Entry9, with no proposition premise. -/
theorem physical_prepared_cached_beacon_entry_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ CachedPreparedMetadataPrefixSupports ready.initial direction stop
            ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
            ready.initial.state.server.pin.binding.identity_key_id beaconSeed root := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_cached_metadata_prefix_supported (n := n) serverSeed beaconSeed root direction stop
  refine ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, ?_⟩
  exact cached_metadata_prefix_prepared_supported ready.initial direction stop
    ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
    ready.initial.state.server.pin.binding.identity_key_id beaconSeed root rfl actualPrefix

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cached_matching_response_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cached_matching_response_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cached_prefix_response_entry_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cached_prefix_response_entry_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.CachedPreparedMetadataPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.CachedPreparedMetadataPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_metadata_prefix_prepared_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_metadata_prefix_prepared_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_cached_beacon_entry_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_cached_beacon_entry_supported

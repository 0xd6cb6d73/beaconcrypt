-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCachedAdPrefix
/-! Exact completed Beacon metadata and the SAME cached response provide the original opening parser, material, commitment, AD and full LE64 header. Actual opening support retains all entered markers and reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}

/-- The SAME completed outcome retains the admitted candidate's original binding, ciphertext, sender and assigned key id. -/
theorem beacon_candidate_completed_fields (state : agreement.AgreementState)
    (control : pqxdh.BeaconInitSent) (binding : session.CompletedRegistrationBinding)
    (response : agreement.ResponsePublic) (ciphertext : Slice U8) (word : RegistrationNativeSecretWord.Word)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (metadata : BeaconCandidateResult state control binding response ciphertext word result)
    (returned : result = .ok (.completed word (.beacon ready))) :
    ready.binding = binding ∧ ready.applicationCiphertext = ciphertext ∧
      ready.candidate.server_binding = control.expected_server_binding ∧
      ready.candidate.assigned_key_id = response.key_id := by
  obtain ⟨candidate, actual, _admitted, sender, assigned, _input⟩ := metadata
  have same := RustM.ok.inj (actual.symm.trans returned)
  cases same
  exact ⟨rfl, rfl, sender, assigned⟩

/-- The SAME actual cached response and completed metadata make every supported original first opening succeed with its exact application and full reached-state roster frame. Metadata/cache inputs remain local prefix outputs. -/
theorem cached_beacon_initial_open_success
    (hmac : PqxdhSecretInputKdf.HmacSha512) (sharedTag root : PqxdhSecretInputKdf.RootOutput)
    (wire : RegistrationNativeWire.Wire) (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial) (response : alloc.vec.Vec U8)
    (packet : registration.ResponsePacket)
    (one : descriptor.application.val.length = 1)
    (decoded : RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
      (TranscriptAuthParts.absSlice response) = some packet)
    (ciphertext : ready.applicationCiphertext = packet.application)
    (associated : ready.binding.associated_data = descriptor.binding.associated_data)
    (sender : ready.candidate.server_binding.identity_key_id = descriptor.candidate.server_identity_key_id)
    (assigned : ready.candidate.assigned_key_id = descriptor.candidate.key_id)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P Unit)
    (rooted : before.2.1.1.roots ready.reference = .root)
    (fields : BuildCommitmentFields descriptor response before.2)
    (result : ((RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P Unit))
    (supported : result ∈ support (simulateQ
      (CellService.impl (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac).source
        (controlWorld direction) stop + CellService.coins)
      ((((openingInitialH (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire
        ready).run owners).run environment).run before))) :
    result.1.1.1 = .ok (.Ok ⟨⟨ready.candidate.server_binding, ready.candidate.assigned_key_id⟩,
      RegistrationPublication.completedBinding ready.binding ready.candidate.assigned_key_id,
      PqxdhServerAuthBeaconFirstOpening.published
        (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1), descriptor.application⟩) ∧
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  obtain ⟨actualPacket, header, digest, context, readback, parsed, base, tag, commitment, ad, kid, headerBytes, cached⟩ :=
    cached_response_opening_frame descriptor response before.2 one fields
  have samePacket := Option.some.inj (readback.symm.trans decoded)
  have application : packet.application = actualPacket.application_ciphertext :=
    congrArg (fun value : registration.ResponsePacket => value.application) samePacket.symm
  have actualParsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context) := by
    rw [ciphertext, associated, sender, application]
    exact parsed
  let plaintext := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined header descriptor.application one
  have plaintextFields := response_plaintext_header header descriptor.application one descriptor.candidate.key_id headerBytes
  have actualHeader : (plaintext.val.take 8).map PqxdhRefinement.absByte = Pqxdh.LE64 ready.candidate.assigned_key_id.val := by
    rw [assigned]
    exact plaintextFields.2.1
  have combined : context.base_ciphertext.val = plaintext.val ++ context.tag.val := by
    change context.base_ciphertext.val = (header.val ++ descriptor.application.val) ++ context.tag.val
    rw [base, tag]
  have actualSender : context.sender_kid = ready.candidate.server_binding.identity_key_id := kid.trans sender.symm
  have material : PqxdhOrderedChainHybrids.material (controlCell 1) =
      (controlWord 1, List.Vector.replicate 12 0) := congrArg Prod.fst (controlCell_slots 1)
  dsimp only at cached
  rw [material] at cached
  have opened := control_selected_initial_open_success hmac sharedTag root wire direction stop ready context plaintext digest
    owners environment before rooted actualParsed plaintextFields.1 actualSender actualHeader combined commitment cached result supported
  have dropped : plaintext.drop 8#usize = descriptor.application := plaintextFields.2.2
  rw [dropped] at opened
  exact opened

/-- The original complete opening has a genuinely supported successful full result, obtained from that computation itself and the SAME local prefix fields. -/
theorem cached_beacon_initial_open_supported
    (hmac : PqxdhSecretInputKdf.HmacSha512) (sharedTag root : PqxdhSecretInputKdf.RootOutput)
    (wire : RegistrationNativeWire.Wire) (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial) (response : alloc.vec.Vec U8)
    (packet : registration.ResponsePacket) (one : descriptor.application.val.length = 1)
    (decoded : RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
      (TranscriptAuthParts.absSlice response) = some packet)
    (ciphertext : ready.applicationCiphertext = packet.application)
    (associated : ready.binding.associated_data = descriptor.binding.associated_data)
    (sender : ready.candidate.server_binding.identity_key_id = descriptor.candidate.server_identity_key_id)
    (assigned : ready.candidate.assigned_key_id = descriptor.candidate.key_id)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P Unit)
    (rooted : before.2.1.1.roots ready.reference = .root)
    (fields : BuildCommitmentFields descriptor response before.2) :
    ∃ result, result ∈ support (simulateQ
      (CellService.impl (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac).source
        (controlWorld direction) stop + CellService.coins)
      ((((openingInitialH (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire
        ready).run owners).run environment).run before)) ∧
      result.1.1.1 = .ok (.Ok ⟨⟨ready.candidate.server_binding, ready.candidate.assigned_key_id⟩,
        RegistrationPublication.completedBinding ready.binding ready.candidate.assigned_key_id,
        PqxdhServerAuthBeaconFirstOpening.published
          (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1), descriptor.application⟩) ∧
      physicalRosterH result.2.2 = physicalRosterH before.2 := by
  obtain ⟨result, supported⟩ := OracleComp.support_nonempty (simulateQ
    (CellService.impl (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac).source
      (controlWorld direction) stop + CellService.coins)
    ((((openingInitialH (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire
      ready).run owners).run environment).run before))
  exact ⟨result, supported, cached_beacon_initial_open_success hmac sharedTag root wire direction stop ready descriptor
    response packet one decoded ciphertext associated sender assigned owners environment before rooted fields result supported⟩

section Control
local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared controlSource × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)

/-- The original same-prefix support retains an actual completed Beacon reference equal to its own Server token reference, alongside every original reached state and response. -/
def CachedOpenedPrefixSupports
    (initial : RegistrationNativeExperiment.Initial n Unit controlSource)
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
      ∃ (response : alloc.vec.Vec U8) (built : StateH n controlSource Unit Unit)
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
        ∃ (owner current : RegistrationNativeBeaconFrontend.Owner controlSource)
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
              ready.agreement.binding.init_fields = beaconPending.binding.init_fields ∧
              descriptor.binding.associated_data =
                (RegistrationResponseExecutor.acceptedResponse beaconPending responsePacket digest).binding.associated_data ∧
              ∃ completed : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon,
                result.1.1.1 = .ok (.completed RegistrationNativeSecretWord.Word.atom (.beacon completed)) ∧
                completed.reference = ready.reference ∧ InvW cfg.setup.hmac result.2.2 ∧
                  result.2.2.1.1.roots completed.reference = .root ∧
                  (physicalRosterH result.2.2)[current.worldOwner]? = some (.inactive .initSent) ∧
                  ∃ opened, opened ∈ support (simulateQ cells
                    ((((openingInitialH cfg.setup
                      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) completed).run result.1.1.2).run result.1.2).run result.2)) ∧
                    opened.1.1.1 = .ok (.Ok ⟨⟨completed.candidate.server_binding, completed.candidate.assigned_key_id⟩,
                      RegistrationPublication.completedBinding completed.binding completed.candidate.assigned_key_id,
                      PqxdhServerAuthBeaconFirstOpening.published
                        (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1), descriptor.application⟩) ∧
                    physicalRosterH opened.2.2 = physicalRosterH result.2.2


/-- Every opening field and physical readiness fact follows from the SAME complete prefix. The supplied pin equality is local to original physical selection. -/
theorem cached_opened_prefix_supported
    (initial : RegistrationNativeExperiment.Initial n Unit controlSource)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (samePin : (⟨edPin, keyId⟩ : pqxdh.ServerBinding) = initial.state.server.pin.binding)
    (supported : CachedAdMatchedPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    CachedOpenedPrefixSupports initial direction stop edPin mlPin keyId seed root := by
  rcases supported with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed,
    responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral,
    preparation, authenticated, newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter,
    rawFields, ad, completed, completedResult, reference, entryValid, entryRoot⟩
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  have pin := control_current_owner_pin initial cells 0 before.1.1.parsedAccepts edPin mlPin keyId
    (some before.1.1.beacons.length, []) createdAfter owner currentOwner created ownerFound currentMetadata
  have pendingFields := control_known_prefix_pending_fields initial controlPrepared direction stop root 0
    createdAfter.1.1.parsedAccepts before.1.1.beacons.length createdAfter published acceptedAfter builtAfter
    (TranscriptAuthParts.absSlice bytes) packet true (.ok (some 0), [some .root]) 0
    (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
    (.ok (some (1#u64, response))) currentOwner beaconPending oneTime builtFound phase bundled accepted built
  have expected : beaconPending.control.expected_server_binding = before.1.1.server.pin.binding :=
    pendingFields.2.trans ((congrArg (fun value => value.binding) pin).trans samePin)
  have completedFields := beacon_candidate_completed_fields _ _ _ _ _ _ _ completed beaconResult completedResult
  have sender : completed.candidate.server_binding.identity_key_id = descriptor.candidate.server_identity_key_id := by
    rw [completedFields.2.2.1, expected, candidate, afterPin]
    rfl
  have assigned : completed.candidate.assigned_key_id = descriptor.candidate.key_id := by
    obtain ⟨sealingPending, header, recorded, commitment, actualView, _state, _material, _sequence, _plaintext, _encoding,
      _prefix, _ad, _sender, _header, candidateFields, _binding, _frame, _cached, publishedFields, readback⟩ := cacheAfter
    have same := Option.some.inj (readback.symm.trans responseDecoded)
    have key := congrArg (fun value : registration.ResponsePacket => value.public.key_id) same
    exact completedFields.2.2.2.trans (key.symm.trans
      (publishedFields.2.2.2.1.trans (congrArg (fun value => value.key_id) candidateFields)))
  have associated : completed.binding.associated_data = descriptor.binding.associated_data := by
    rw [completedFields.1]
    exact ad.symm
  have one : descriptor.application.val.length = 1 := by rw [app]; rfl
  obtain ⟨opened, openedSupport, openedReply, openedRoster⟩ := cached_beacon_initial_open_supported
    controlHmac controlTag root
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    direction stop completed descriptor response
    (RegistrationNativeWire.responsePacket responseView) one responseDecoded completedFields.2.1 associated sender assigned
    entryResult.1.1.2 entryResult.1.2 entryResult.2 entryRoot cacheAfter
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
    app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner,
    beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed, responseView, storedScalar,
    responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated,
    newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter, rawFields, ad,
    completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster⟩

section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- ONE original Physical packet, its OWN Ready and ONE original Prepared retain the SAME successful complete opening and physical readiness on their full actual supported prefix, with no proposition premise. -/
theorem physical_prepared_cached_opened_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit controlSource,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ CachedOpenedPrefixSupports ready.initial direction stop
            ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
            ready.initial.state.server.pin.binding.identity_key_id beaconSeed root := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_cached_ad_matched_supported (n := n) serverSeed beaconSeed root direction stop
  exact ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared,
    cached_opened_prefix_supported ready.initial direction stop _ _ _ beaconSeed root rfl actualPrefix⟩

end Physical

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_candidate_completed_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_candidate_completed_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_beacon_initial_open_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_beacon_initial_open_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_beacon_initial_open_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_beacon_initial_open_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.CachedOpenedPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.CachedOpenedPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_opened_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_opened_prefix_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_cached_opened_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_cached_opened_supported

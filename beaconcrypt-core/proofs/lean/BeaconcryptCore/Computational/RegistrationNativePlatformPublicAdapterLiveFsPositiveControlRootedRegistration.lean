-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFinishObservations
/-! One chosen original post result retains the actual selected root observation, complete raw supports and unchanged five-call client at the same reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat}
local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared controlSource × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)
local notation "FinishResult" => ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)

/-- The SAME complete raw prefix also supports the unchanged original public registration client at its exact complete private bookkeeping and reached H state. -/
def RootedRegistrationSupports
    (initial : RegistrationNativeExperiment.Initial n Unit controlSource)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle controlSource Unit) : Prop :=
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
                    physicalRosterH opened.2.2 = physicalRosterH result.2.2 ∧
                    ∃ finished : FinishResult,
                      finished.1.1.1 = .ok (some (TranscriptAuthParts.absSlice descriptor.application)) ∧
                      physicalRosterH finished.2.2 = (physicalRosterH result.2.2).set current.worldOwner (.established
                        ⟨completed.candidate.assigned_key_id, ⟨completed.candidate.server_binding, completed.candidate.assigned_key_id⟩,
                          (RegistrationPublication.completedBinding completed.binding completed.candidate.assigned_key_id).associated_data⟩
                        (PqxdhServerAuthBeaconFirstOpening.published
                          (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1))) ∧
                      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last finished.2.1 = some .root ∧
                      (∀ exposed : Bool,
                        finished ∈ support (simulateQ cells
                          ((((simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
                            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
                            0 before.1.1.beacons.length (some responsePacket))
                            RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
                            localBefore.1.1).run localBefore.1.2).run localBefore.2)) ∧
                        ((finished.1.1.1, finished.2.1),
                          RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
                            finished.1.1.2 finished.1.2 finished.2.2) ∈ support (simulateQ cells
                          ((finishH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
                            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
                            0 before.1.1.beacons.length (some responsePacket)).run built))) ∧
                      (∀ (parsed : Nat) (raw : Slice U8),
                        TranscriptAuthParts.absSlice raw = TranscriptAuthParts.absSlice response →
                        ((some (TranscriptAuthParts.absSlice descriptor.application), finished.2.1),
                          RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
                            finished.1.1.2 finished.1.2 finished.2.2) ∈ support (simulateQ cells
                          ((lowH cfg 0 parsed (.inl (.inr (.finish before.1.1.beacons.length raw)))).run built))) ∧
                      ∃ createdClient publishedClient acceptedClient builtClient finishedClient,
                        createdClient = ordinaryAfterH (.create edPin.to_slice mlPin.to_slice keyId)
                          (some before.1.1.beacons.length) [] before client ∧
                        publishedClient = ordinaryAfterH (.bundle before.1.1.beacons.length)
                          (some (TranscriptAuthParts.absSlice bytes)) [] createdAfter createdClient ∧
                        acceptedClient = ordinaryAfterH (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext
                          (TranscriptAuthParts.absSlice bytes) fits)) (some 0) [some .root] published publishedClient ∧
                        builtClient = ordinaryAfterH (.build 0 none)
                          (some (⟨TranscriptAuthParts.absSlice response, 1#u64⟩ : PqxdhServerRegistrationPublication.Response))
                          [] after acceptedClient ∧
                        ∃ responseFits : (TranscriptAuthParts.absSlice response).length ≤ Usize.max,
                          finishedClient = ordinaryAfterH (.finish 0 (RegistrationNativePlatformOrdinarySourceRouting.plaintext
                            (TranscriptAuthParts.absSlice response) responseFits))
                            (some (TranscriptAuthParts.absSlice descriptor.application)) finished.2.1 built builtClient ∧
                          (some (TranscriptAuthParts.absSlice descriptor.application),
                            (finishedClient, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
                              finished.1.1.2 finished.1.2 finished.2.2)) ∈ support (simulateQ cells
                            ((simulateQ (ordinaryClientH cfg 0 controlTarget initial.public.serverKeyId ⟨0, 0⟩ (some 0))
                              (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient edPin mlPin keyId)).run
                              (client, before)))

/-- The SAME actual opened prefix chooses one supported post result and retains its literal selected-root observation through the complete raw and public registration client. -/
theorem rooted_registration_supported
    (initial : RegistrationNativeExperiment.Initial n Unit controlSource)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle controlSource Unit)
    (empty : initial.state.beacons = [])
    (supported : CachedOpenedPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    RootedRegistrationSupports initial direction stop edPin mlPin keyId seed root client := by
  rcases supported with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, creation, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, candidateMetadata, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions,
    builtControl, builtPin, owner, currentOwner, beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed,
    responseView, storedScalar, responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral,
    preparation, authenticated, newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter,
    rawFields, ad, completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster⟩
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  let wire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
  let localBefore := (((maskNativeH builtAfter.1.1).beacons, envPartH (maskNativeH builtAfter.1.1).server.world),
    (([] : List (Option CellService.Handle)), ((maskNativeH builtAfter.1.1, builtAfter.1.2), builtAfter.2)))
  let established : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH :=
    ⟨⟨completed.candidate.server_binding, completed.candidate.assigned_key_id⟩,
      RegistrationPublication.completedBinding completed.binding completed.candidate.assigned_key_id,
      PqxdhServerAuthBeaconFirstOpening.published (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1), descriptor.application⟩
  obtain ⟨finished, post, reply, installed, observed⟩ := beacon_post_ready_observed_supported cfg.setup wire cells
    before.1.1.beacons.length currentOwner completed established entryResult.1.1.2 entryResult.1.2 entryResult.2
    opened openedSupport openedReply openedRoster physical
  have lastRoot : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last finished.2.1 = some .root := by
    rw [observed]
    have actual := beacon_entry_last cfg 0 true currentOwner oneTime
      (RegistrationResponseExecutor.acceptedResponse beaconPending (RegistrationNativeWire.responsePacket responseView) digest)
      cells preparedResult.1.1.2 preparedResult.1.2 preparedResult.2 entryResult
      RegistrationNativeSecretWord.Word.atom completed entrySupported completedResult
    rw [entryRoot] at actual
    exact actual
  have joint (exposed : Bool) : finished ∈ support (simulateQ cells
      ((((simulateQ (finishHandlerH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire
        0 before.1.1.beacons.length (some (RegistrationNativeWire.responsePacket responseView)))
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
        localBefore.1.1).run localBefore.1.2).run localBefore.2)) := by
    have agreement : entryResult ∈ support (simulateQ cells
        ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed currentOwner oneTime 0)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
            (RegistrationResponseExecutor.acceptedResponse beaconPending (RegistrationNativeWire.responsePacket responseView) digest))).run
              preparedResult.1.1.2).run preparedResult.1.2).run preparedResult.2)) := by
      rw [← beacon_driver_exposure_eq cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge true exposed currentOwner oneTime 0]
      exact entrySupported
    exact beacon_finish_client_joint_supported cfg cells 0 before.1.1.beacons.length exposed wire
      (some (RegistrationNativeWire.responsePacket responseView)) currentOwner oneTime
      (RegistrationResponseExecutor.acceptedResponse beaconPending (RegistrationNativeWire.responsePacket responseView) digest)
      completed RegistrationNativeSecretWord.Word.atom localBefore.1.1 localBefore.1.2 localBefore.2 preparedResult entryResult finished
      preparation authenticated agreement completedResult post
  have allFlags (exposed : Bool) := And.intro (joint exposed)
    (finish_h_client_supported cfg cells 0 before.1.1.beacons.length exposed wire
      (some (RegistrationNativeWire.responsePacket responseView)) builtAfter finished (joint exposed))
  have rawFinished (parsed : Nat) (raw : Slice U8)
      (sameBytes : TranscriptAuthParts.absSlice raw = TranscriptAuthParts.absSlice response) :
      ((some (TranscriptAuthParts.absSlice descriptor.application), finished.2.1),
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
          finished.1.1.2 finished.1.2 finished.2.2) ∈ support (simulateQ cells
        ((lowH cfg 0 parsed (.inl (.inr (.finish before.1.1.beacons.length raw)))).run builtAfter)) := by
    let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
      (n := n) (source := controlSource) (KemSK := Unit) cfg.selectedAccept
        (.inl (.inl (parsed, .inl (.inr (.finish before.1.1.beacons.length raw)))))
    have actual := (allFlags exposed).2
    rw [reply] at actual
    have decodedResponse : RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
        (TranscriptAuthParts.absSlice response) = some (RegistrationNativeWire.responsePacket responseView) := by
      simpa only [RegistrationNativePlatformConcreteSource.wire] using responseDecoded
    apply raw_finish_h_supported cfg cells 0 parsed before.1.1.beacons.length raw builtAfter
      (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH finished.1.1.2 finished.1.2 finished.2.2)
      (TranscriptAuthParts.absSlice descriptor.application) finished.2.1
    rw [sameBytes, decodedResponse]
    exact actual
  have ownerZero : before.1.1.beacons.length = 0 := by
    change initial.state.beacons.length = 0
    rw [empty]
    rfl
  obtain ⟨c1, c2, c3, c4, c1eq, c2eq, c3eq, c4eq, prefixSupport⟩ :=
    registration_prefix_client_supported cfg cells 0 controlTarget initial.public.serverKeyId ⟨0, 0⟩ (some 0)
      edPin mlPin keyId before.1.1.beacons.length 0 (TranscriptAuthParts.absSlice bytes) fits packet decoded
      (⟨TranscriptAuthParts.absSlice response, 1#u64⟩ : PqxdhServerRegistrationPublication.Response)
      [some .root] [] client before createdAfter published acceptedAfter builtAfter created bundled rawAccepted rawBuilt
  have responseFits : (TranscriptAuthParts.absSlice response).length ≤ Usize.max := by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using response.property
  have lastRaw := rawFinished builtAfter.1.1.parsedAccepts
    (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice response) responseFits)
    (raw_finish_plaintext_bytes (TranscriptAuthParts.absSlice response) responseFits)
  change ((some (TranscriptAuthParts.absSlice descriptor.application), finished.2.1),
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH finished.1.1.2 finished.1.2 finished.2.2) ∈
    support (simulateQ cells ((lowH cfg 0 builtAfter.1.1.parsedAccepts (.inl (.inr (.finish before.1.1.beacons.length
      (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice response) responseFits))))).run builtAfter)) at lastRaw
  rw [ownerZero] at lastRaw
  obtain ⟨c5, c5eq, fullSupport⟩ := registration_finish_client_supported cfg cells 0 controlTarget
    initial.public.serverKeyId ⟨0, 0⟩ (some 0) edPin mlPin keyId
    (⟨TranscriptAuthParts.absSlice response, 1#u64⟩ : PqxdhServerRegistrationPublication.Response)
    responseFits (TranscriptAuthParts.absSlice descriptor.application) finished.2.1 client c4 before builtAfter
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH finished.1.1.2 finished.1.2 finished.2.2)
    prefixSupport lastRaw
  exact ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled, creation,
    decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending,
    candidateMetadata, afterPin, afterControl, selected, found, vacant, response, builtAfter, descriptor, candidate,
    app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner,
    beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed, responseView, storedScalar,
    responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated,
    newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter, rawFields, ad,
    completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster,
    finished, reply, installed, lastRoot, allFlags, rawFinished, c1, c2, c3, c4, c5,
    c1eq, c2eq, c3eq, c4eq, responseFits, c5eq, fullSupport⟩

section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- ONE original physical packet, its OWN Ready and ONE original Prepared jointly support the original five-call client at that Ready's stored public pin, deriving all raw support and emptiness cuts internally. -/
theorem physical_prepared_rooted_registration_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit controlSource,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ RootedRegistrationSupports ready.initial direction stop
            ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
            ready.initial.state.server.pin.binding.identity_key_id beaconSeed root initialClientH := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_cached_opened_supported (n := n) serverSeed beaconSeed root direction stop
  exact ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared,
    rooted_registration_supported ready.initial direction stop _ _ _ beaconSeed root initialClientH owners actualPrefix⟩

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RootedRegistrationSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RootedRegistrationSupports
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_registration_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.rooted_registration_supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_registration_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_rooted_registration_supported

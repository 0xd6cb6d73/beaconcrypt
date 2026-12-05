-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconFinishSupport
/-! The actual Beacon driver retains the original pool-only KEM routing under the supplied raw-call exposure flag. Complete Finish support is composed from one physical prefix and its exact reached opening and installation states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

private theorem beacon_old_exposure_eq
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (first second : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) :
    beaconOldH (n := n) (P := P) setup selected pairs publicKey challenge first owner oneTime =
      beaconOldH setup selected pairs publicKey challenge second owner oneTime := by
  funext query
  rcases query with ⟨query, word⟩
  cases query <;> first | rfl | (rename_i ciphertext; cases ciphertext <;> rfl)

/-- The actual saved-owner Beacon driver issues only its original pool decapsulation route; exposed does not alter any of its full-state query computations. -/
theorem beacon_driver_exposure_eq
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (first second : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat) :
    beaconDriverH (n := n) (P := P) setup selected pairs publicKey challenge first owner oneTime rootIndex =
      beaconDriverH setup selected pairs publicKey challenge second owner oneTime rootIndex := by
  funext query
  cases query with
  | inl query => rfl
  | inr query => exact congrFun (beacon_old_exposure_eq setup selected pairs publicKey challenge first second owner oneTime) query


section Control
local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared controlSource × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)
local notation "FinishResult" => ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State controlSource) × EnvH) × (List (Option CellService.Handle) × StateH n controlSource Unit Unit)

/-- The original same-prefix support retains an actual completed Beacon reference equal to its own Server token reference, alongside every original reached state and response. -/
def FinishedPrefixSupports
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
                    physicalRosterH opened.2.2 = physicalRosterH result.2.2 ∧
                    ∃ finished : FinishResult,
                      finished.1.1.1 = .ok (some (TranscriptAuthParts.absSlice descriptor.application)) ∧
                      physicalRosterH finished.2.2 = (physicalRosterH result.2.2).set current.worldOwner (.established
                        ⟨completed.candidate.assigned_key_id, ⟨completed.candidate.server_binding, completed.candidate.assigned_key_id⟩,
                          (RegistrationPublication.completedBinding completed.binding completed.candidate.assigned_key_id).associated_data⟩
                        (PqxdhServerAuthBeaconFirstOpening.published
                          (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1))) ∧
                      ∀ exposed : Bool,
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
                            0 before.1.1.beacons.length (some responsePacket)).run built))



/-- One actual prefix internally supplies opening, physical readiness, installed kernel and the complete original Finish at every actual exposure flag, with SAME sequential full states. -/
theorem finished_prefix_supported
    (initial : RegistrationNativeExperiment.Initial n Unit controlSource)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (supported : CachedOpenedPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    FinishedPrefixSupports initial direction stop edPin mlPin keyId seed root := by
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
  obtain ⟨finished, post, reply, installed⟩ := beacon_post_ready_supported cfg.setup wire cells before.1.1.beacons.length
    currentOwner completed established entryResult.1.1.2 entryResult.1.2 entryResult.2 opened openedSupport openedReply openedRoster physical
  refine ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled, creation,
    decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted, receipt, valid, pending,
    candidateMetadata, afterPin, afterControl, selected, found, vacant, response, builtAfter, descriptor, candidate,
    app, descriptorPin, responseFields, adReceipt, built, rawBuilt, builtSessions, builtControl, builtPin, owner, currentOwner,
    beaconPending, oneTime, ownerFound, builtFound, phase, currentMetadata, currentSeed, responseView, storedScalar,
    responseDecoded, digest, preparedResult, state, entryResult, storedEphemeral, preparation, authenticated,
    newState, input, entrySupported, beaconResult, cacheAfter, adCacheAfter, rawFields, ad,
    completed, completedResult, reference, entryValid, entryRoot, physical, opened, openedSupport, openedReply, openedRoster,
    finished, reply, installed, ?_⟩
  intro exposed
  have agreement : entryResult ∈ support (simulateQ cells
      ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed currentOwner oneTime 0)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
          (RegistrationResponseExecutor.acceptedResponse beaconPending (RegistrationNativeWire.responsePacket responseView) digest))).run
            preparedResult.1.1.2).run preparedResult.1.2).run preparedResult.2)) := by
    rw [← beacon_driver_exposure_eq cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge true exposed currentOwner oneTime 0]
    exact entrySupported
  have joint := beacon_finish_client_joint_supported cfg cells 0 before.1.1.beacons.length exposed wire
    (some (RegistrationNativeWire.responsePacket responseView)) currentOwner oneTime
    (RegistrationResponseExecutor.acceptedResponse beaconPending (RegistrationNativeWire.responsePacket responseView) digest)
    completed RegistrationNativeSecretWord.Word.atom localBefore.1.1 localBefore.1.2 localBefore.2 preparedResult entryResult finished
    preparation authenticated agreement completedResult post
  exact ⟨joint, finish_h_client_supported cfg cells 0 before.1.1.beacons.length exposed wire
    (some (RegistrationNativeWire.responsePacket responseView)) builtAfter finished joint⟩

section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- ONE original Physical packet, its OWN Ready and ONE original Prepared retain the SAME successful complete Finish and installed physical kernel on their full actual supported prefix, with no proposition premise. -/
theorem physical_prepared_finished_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit controlSource,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ FinishedPrefixSupports ready.initial direction stop
            ready.initial.state.server.pin.binding.identity_public_key ready.initial.state.server.pin.public_key
            ready.initial.state.server.pin.binding.identity_key_id beaconSeed root := by
  obtain ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared, actualPrefix⟩ :=
    physical_prepared_cached_opened_supported (n := n) serverSeed beaconSeed root direction stop
  exact ⟨physical, sampled, ready, returned, seed, owners, prepared, preparedSupport, samePrepared,
    finished_prefix_supported ready.initial direction stop _ _ _ beaconSeed root actualPrefix⟩

end Physical

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_exposure_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_exposure_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.FinishedPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.FinishedPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_prefix_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_finished_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_finished_supported

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBundlePendingFields
/-! The actual cold Create fixes its selected owner's entire supplied pin structurally. Same-prefix pending fields are recovered from the current InitSent phase after real Accept and Build effects, without identifying private data from public bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat}

/-- The same actual cold Create stores exactly its supplied full pin at its structural appended slot, without a public-key inverse. -/
theorem control_created_owner_pin
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (reply : Option Nat × List (Option CellService.Handle))
    (after : StateH n source Unit Unit) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (supported : (reply, after) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsed
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
          (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (found : after.1.1.beacons[(cold (KemSK := Unit)
      (RegistrationNativeKemServerState.project initial.state, ())).1.1.beacons.length]? = some owner) :
    owner.pin = ⟨⟨edPin, keyId⟩, mlPin⟩ := by
  obtain ⟨_reply, ⟨identity, scalar, worldOwner, owners⟩, _provider⟩ :=
    control_raw_create_pool initial impl index parsed edPin mlPin keyId (reply, after) supported
  rw [owners, List.getElem?_concat_length] at found
  have same := Option.some.inj found
  exact (congrArg (fun actual => actual.pin) same).symm

/-- The current signed owner's immutable metadata retains that exact same supplied full pin through actual publication and later Server calls. -/
theorem control_current_owner_pin
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (reply : Option Nat × List (Option CellService.Handle))
    (after : StateH n source Unit Unit) (owner current : RegistrationNativeBeaconFrontend.Owner source)
    (supported : (reply, after) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsed
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
          (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (found : after.1.1.beacons[(cold (KemSK := Unit)
      (RegistrationNativeKemServerState.project initial.state, ())).1.1.beacons.length]? = some owner)
    (metadata : RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner) :
    current.pin = ⟨⟨edPin, keyId⟩, mlPin⟩ :=
  (congrArg (fun actual => actual.pin) metadata).trans
    (control_created_owner_pin initial impl index parsed edPin mlPin keyId reply after owner supported found)

/-- Identifying the same reached owner and its current InitSent constructor retains the actual pending coherence and expected pin, rather than choosing a second publication. -/
theorem control_known_prefix_pending_fields
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (root : PqxdhSecretInputKdf.RootOutput) (index parsed ownerIndex : Nat)
    (before published accepted built : StateH n source Unit Unit) (bytes : Pqxdh.Bytes)
    (packet : registration.InitPacket) (exposed : Bool)
    (acceptReply : RustM (Option Nat) × List (Option CellService.Handle))
    (token : Nat) (application : Option (Slice U8)) (buildReply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (current : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (found : built.1.1.beacons[ownerIndex]? = some current) (phase : current.phase = .initSent pending oneTime) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    ((some bytes, []), published) ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.bundle ownerIndex)))).run before)) →
    (acceptReply, accepted) ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run published)) →
    (buildReply, built) ∈ support (simulateQ cells
      ((buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
        token application).run accepted)) →
    pending.control.expected_server_binding = pending.binding.server_pin.binding ∧
      pending.control.expected_server_binding = current.pin.binding := by
  dsimp only
  intro bundled acceptSupported buildSupported
  obtain ⟨actual, actualPending, actualOneTime, actualFound, actualPhase, coherent, expected⟩ :=
    control_prefix_pending_fields initial prepared direction stop root index parsed ownerIndex before published accepted built
      bytes packet exposed acceptReply token application buildReply bundled acceptSupported buildSupported
  have same : actual = current := Option.some.inj (actualFound.symm.trans found)
  subst actual
  have phases : RegistrationNativeBeaconFrontend.Phase.initSent actualPending actualOneTime = .initSent pending oneTime :=
    actualPhase.symm.trans phase
  cases phases
  exact ⟨coherent, expected⟩

/-- Forward fields of the same actual response establish the original Beacon identity and selected-ciphertext gates once its published expected binding is the same Server binding. -/
theorem control_matching_response_fields
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (current : pqxdh.ServerState) (next : U64) (binding : pqxdh.ServerBinding)
    (root : PqxdhSecretInputKdf.RootOutput) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source Unit Unit) (pending : registration.BeaconPending)
    (metadata : ControlPacketCandidateReady initial prepared identity keys ready)
    (candidate : descriptor.candidate = completionCandidate current next ready.agreement.pending binding)
    (response : BuildResponseFields (controlRuntime initial prepared).setup.source root descriptor bytes after)
    (expected : pending.control.expected_server_binding = binding) :
    let cfg := controlRuntime initial prepared
    ∃ (view : registration.SignedResponseView) (scalar : PqxdhJointGapDh.ScalarBytes),
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket view) ∧
      (RegistrationNativeWire.responsePacket view).public.identity_key = pending.control.expected_server_binding.identity_public_key ∧
      (RegistrationNativeWire.responsePacket view).public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray cfg.challenge ∧
      (RegistrationNativeWire.responsePacket view).public.ephemeral_key = PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) := by
  obtain ⟨view, scalar, decoded, challenge, ephemeral, identityField, _keyId, _length⟩ :=
    control_response_challenge_fields initial prepared identity keys ready current next binding root descriptor bytes after metadata candidate response
  refine ⟨view, scalar, decoded, ?_, challenge, ephemeral⟩
  change view.identity_key = pending.control.expected_server_binding.identity_public_key
  rw [expected]
  exact identityField

local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option CellService.Handle) × StateH n source Unit Unit)

/-- The same concrete raw prefix and returned response supply every local preparation/Entry gate internally; only the supplied pin's equality to its selected Server binding remains for the physical caller's original pin query. -/
theorem control_prefix_response_entry_supported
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
    (response : BuildResponseFields (controlRuntime initial controlPrepared).setup.source root descriptor responseBytes built)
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
          pending.control (RegistrationResponseExecutor.completedBinding pending digest) responsePacket.public responsePacket.application RegistrationNativeSecretWord.Word.atom result.1.1.1 := by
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
  obtain ⟨view, scalar, decoded, responseIdentity, challenge, ephemeral⟩ := control_matching_response_fields initial controlPrepared
    identity keys ready serverControl next binding root descriptor responseBytes built pending metadata candidate response expectedBinding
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
  exact ⟨view, scalar, decoded, digest, preparedResult, state, result, ephemeral,
    preparedSupport, authenticated, newState, input, entrySupport, fields⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_owner_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_owner_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_known_prefix_pending_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_known_prefix_pending_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_response_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_response_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_response_entry_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_response_entry_supported

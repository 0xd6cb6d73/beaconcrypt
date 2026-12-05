-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildResponseFrontend
/-! One original physical startup and preparation supply a complete actual raw registration and Build prefix whose returned response retains its parser and same installed-kernel provenance. Every component belongs to those same sequential reached states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Reading those same returned bytes recovers all four actual candidate fields and the sequence-one ciphertext size. -/
theorem build_response_readback (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source P KemSK)
    (supported : BuildResponseFields crypto root descriptor bytes after) :
    ∃ view : registration.SignedResponseView,
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket view) ∧
      view.identity_key = descriptor.candidate.server_identity_public_key ∧
      view.ephemeral_key = descriptor.candidate.ephemeral_public_key ∧
      view.kem_cipher_text = descriptor.candidate.kem_ciphertext ∧ view.key_id = descriptor.candidate.key_id ∧
      view.application_ciphertext.val.length = 89 := by
  obtain ⟨_kernel, completed, _published, view, _current, _peer, _bytesEq, _sending, _receiving,
    _sendChain, _receiveChain, candidate, _binding, length, _fullBinding, _fullControl,
    _encoded, fields, decoded, _found, _installed, _peerKernel⟩ := supported
  obtain ⟨identity, ephemeral, kem, key, ciphertext⟩ := fields
  exact ⟨view, decoded,
    identity.trans (congrArg (fun value => value.server_identity_public_key) candidate),
    ephemeral.trans (congrArg (fun value => value.ephemeral_public_key) candidate),
    kem.trans (congrArg (fun value => value.kem_ciphertext) candidate),
    key.trans (congrArg (fun value => value.key_id) candidate), by simpa only [ciphertext] using length⟩

section Physical
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
  RegistrationAuthenticationExecutor.begin

/-- One actual cold raw prefix carries the same published packet, selected-root token, immutable receipt and complete sequential states. -/
def ResponseBuiltPrefixSupports
    (initial : RegistrationNativeExperiment.Initial n Unit control)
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
    after.1.1.server.pin = before.1.1.server.pin ∧ after.1.1.server.control = before.1.1.server.control ∧
    ∃ selected, (projW cfg.setup.source root after).1.1.1.server.world.world.1.server = some selected ∧
      (∀ key, selected.records.server.peers key = none) ∧
      ∃ (response : alloc.vec.Vec U8) (built : StateH n control Unit Unit)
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
        built.1.1.server.pin = after.1.1.server.pin

/-- The same physical packet, its own Ready and one original Prepared yield the response-bearing raw Build prefix with all local fields derived internally. -/
theorem physical_prepared_response_built_prefix_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit control,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ ResponseBuiltPrefixSupports ready.initial direction stop edPin mlPin keyId beaconSeed root := by
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  let : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  obtain ⟨physical, sampled, ready, returned, retained, owners, prepared, preparedSupport, preparedEq, registrationSupport⟩ :=
    physical_prepared_bound_build_input_supported (n := n) serverSeed beaconSeed root
      (controlWorld direction) stop edPin mlPin keyId
  refine ⟨physical, sampled, ready, returned, retained, owners, prepared, preparedSupport, preparedEq, ?_⟩
  obtain ⟨owned, _owners, _sessions, _consumed, counter, pinKey, _configured⟩ := control_ready_fields physical ready returned
  rcases registrationSupport with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, afterPin, afterControl, selected, found, vacant⟩
  obtain ⟨descriptor, response, builtAfter, candidate, app, descriptorPin, _responseControl, _responseId, responseFields, built, builtSessions, builtControl, builtPin⟩ :=
    control_build_h_response_supported ready.initial controlPrepared owned root direction stop 1#u64 token
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload rfl acceptedAfter sessions
      (binding.trans afterPin.symm)
      (pending.trans (congrArg (fun actual => actual.binding) afterPin.symm))
      (by rw [afterPin]; change ready.initial.state.server.pin.public_key = ready.initial.credential.publicKey
          simpa only [owned] using pinKey)
      (by rw [afterControl]; change pqxdh.server_next_key_id ready.initial.state.server.control = _
          rw [counter]; exact next_key_zero)
      selected found (vacant 1#u64) rooted
  exact ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled,
    metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted,
    receipt, valid, pending, afterPin, afterControl, selected, found, vacant,
    response.encoded, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, built,
    control_default_raw_build_supported (controlRuntime ready.initial controlPrepared)
      (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
      0 acceptedAfter.1.1.parsedAccepts 0 acceptedAfter builtAfter 1#u64 response.encoded built,
    builtSessions, builtControl, builtPin⟩

end Physical
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_response_readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_response_readback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ResponseBuiltPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ResponseBuiltPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_response_built_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_response_built_prefix_supported

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBoundBuildInput
/-! The actual H Build keeps its original opening mask, one-use frontend and fresh reached-state rejoin. Local token and constructor fields are consumed by the full operational path; the physical wrapper must derive them from the same initialized prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- Actual H Build consumes the same token once, preserves all reached effects, and commits the successful original publication. -/
theorem control_build_h_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.credential)
    (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (next : U64) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (one : application.val.length = 1)
    (before : StateH n control Unit Unit)
    (roster : before.1.1.server.sessions = [some ready])
    (samePin : ready.agreement.binding.server_pin = before.1.1.server.pin)
    (sameBinding : ready.agreement.pending.server_binding = before.1.1.server.pin.binding)
    (pinKey : before.1.1.server.pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id before.1.1.server.control = .ok (.Ok next))
    (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers next = none)
    (rooted : before.1.1.roots ready.reference = .root) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    ∃ (published : peer.PublishedPeer (alloc.vec.Vec U8)) (after : StateH n control Unit Unit),
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      (.ok (some (next, published.encoded)), after) ∈ support (simulateQ cells
        ((buildH cfg.setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
          cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
          0 (some application)).run before)) ∧
      after.1.1.server.sessions = [none] ∧ after.1.1.server.control = ⟨next⟩ ∧
      after.1.1.server.pin = before.1.1.server.pin := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let masked : StateH n control Unit Unit := ((maskNativeH before.1.1, before.1.2), before.2)
  let front := frontendPartH (maskNativeH before.1.1).server
  obtain ⟨published, middle, publishedControl, publishedId, member⟩ :=
    control_frontend_build_zero_supported initial prepared owned root direction stop next ready application one
      front roster samePin sameBinding pinKey allocated masked selected
      ((server_store_render cfg.setup.source root before masked (server_store_mask before)).trans found) vacant rooted
  refine ⟨published, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinFrontendH
    { front with «control» := ⟨next⟩, sessions := [none] } middle,
    publishedControl, publishedId, ?_, rfl, rfl, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run, simulateQ_map, support_map]
  exact ⟨((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩, sessions := [none] }), middle), member, rfl⟩

/-- One actual cold raw prefix carries the same published packet, selected-root token, immutable receipt and complete sequential states. -/
def BuiltPrefixSupports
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
      ∃ (response : alloc.vec.Vec U8) (built : StateH n control Unit Unit),
        (.ok (some (1#u64, response)), built) ∈ support (simulateQ cells
          ((buildH cfg.setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
            cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
            0 (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)).run after)) ∧
        built.1.1.server.sessions = [none] ∧ built.1.1.server.control = ⟨1#u64⟩ ∧
        built.1.1.server.pin = after.1.1.server.pin

section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler

/-- The original physical startup and one original preparation draw supply the same raw registration prefix and actual one-use H Build, without caller admission fields. -/
theorem physical_prepared_built_prefix_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
          prepared = controlPrepared ∧ BuiltPrefixSupports ready.initial direction stop edPin mlPin keyId beaconSeed root := by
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
  obtain ⟨response, builtAfter, _responseControl, _responseId, built, builtSessions, builtControl, builtPin⟩ :=
    control_build_h_supported ready.initial controlPrepared owned root direction stop 1#u64 token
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
    response.encoded, builtAfter, built, builtSessions, builtControl, builtPin⟩

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_h_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BuiltPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BuiltPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_built_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_built_prefix_supported

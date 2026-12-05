-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnerPrefix
/-! The private identity seed is retained from the original chosen Create draw, rather than reconstructed from its public key. The same actual publication and its current owner remain associated through signing and phase update. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhSecretInputKdf (RootOutput)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat}

/-- The original chosen seed and same created owner remain attached to one complete successful publication witness. -/
theorem seeded_publication_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n source Unit Unit) (seed : RootOutput) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ createdAfter raw after packet keys, ∃ owner : RegistrationNativeBeaconFrontend.Owner source,
      (.ok (some before.1.1.beacons.length), createdAfter) ∈ support (simulateQ cells
        ((createH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge edPin mlPin keyId).run before)) ∧
      (.ok (some raw), after) ∈ support (simulateQ cells
        ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge cfg.writer before.1.1.beacons.length).run createdAfter)) ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (absBytes packet.identity_key) =
        some (cfg.setup.joint.publicKeys seed).ed25519 ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      (TranscriptAuthParts.absSlice raw).length = 1490 ∧
      frontendImage after = frontendImage before ∧
      createdAfter.1.1.beacons[before.1.1.beacons.length]? = some owner ∧ owner.identitySeed = seed := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨prekey, born, worldOwner, createdAfter, createdSupport, owners⟩ :=
    create_seed_supported cfg world stop edPin mlPin keyId before seed
  let owner := RegistrationNativeBeaconBirth.owner cfg.setup source
    ⟨⟨edPin, keyId⟩, mlPin⟩ seed prekey born worldOwner
  have present : createdAfter.1.1.beacons[before.1.1.beacons.length]? = some owner := by
    rw [owners]
    simp only [List.getElem?_append_right, Nat.le_refl, Nat.sub_self, List.getElem?_cons_zero]
    rfl
  obtain ⟨raw, after, published⟩ := bundle_exists controlTag controlHmac
    cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    world stop before.1.1.beacons.length owner createdAfter present rfl
  obtain ⟨selectedOwner, packet, keys, selectedFound, decoded, identityRead, tupleRead, size⟩ :=
    bundle_fields controlTag controlHmac cfg.checks cfg.representation cfg.created cfg.selected
      cfg.pairs cfg.publicKey cfg.challenge world stop before.1.1.beacons.length
      createdAfter after raw published
  have sameOwner : selectedOwner = owner := Option.some.inj (selectedFound.symm.trans present)
  subst selectedOwner
  refine ⟨createdAfter, raw, after, packet, keys, owner, createdSupport, published, decoded,
    identityRead, tupleRead, size, ?_, present, rfl⟩
  exact (bundle_image cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge cfg.writer before.1.1.beacons.length
    createdAfter (.ok (some raw), after)
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ published)).trans
    (create_image cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
      cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId before
      (.ok (some before.1.1.beacons.length), createdAfter)
      (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ createdSupport))

/-- One actual cold raw prefix carries the same published packet, selected-root token, immutable receipt and complete sequential states. -/
def SeededBuildInputSupports
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput) : Prop :=
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  ∃ createdAfter bytes published packet keys ready after,
    ∃ fits : (TranscriptAuthParts.absSlice bytes).length ≤ Usize.max,
    ((some before.1.1.beacons.length, []), createdAfter) ∈ support (simulateQ cells
      ((lowH cfg 0 before.1.1.parsedAccepts (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) ∧
    (∃ owner : RegistrationNativeBeaconFrontend.Owner source,
      createdAfter.1.1.beacons[before.1.1.beacons.length]? = some owner ∧ owner.identitySeed = seed) ∧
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
      ∀ key, selected.records.server.peers key = none


/-- Actual original publication derives the matching key and first-root state internally before the same selected public Accept. -/
theorem seeded_bound_build_input_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed : PqxdhSecretInputKdf.RootOutput)
    (initialEmpty : initial.state.server.consumed = []) (initialAttempt : initial.state.parsedAccepts = 0)
    (root : PqxdhSecretInputKdf.RootOutput) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial controlPrepared).setup.source root
      (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ()))).1.1.1.server.world.world.1.server = some selected)
    (vacant : ∀ key, selected.records.server.peers key = none) :
    SeededBuildInputSupports initial world stop edPin mlPin keyId seed root := by
  dsimp only [SeededBuildInputSupports]
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  obtain ⟨createdAfter, bytes, published, packet, keys, owner, typedCreated, typedBundled,
    decoded, identityRead, tupleRead, size, image, ownerFound, ownerSeed⟩ :=
    seeded_publication_supported initial controlPrepared world stop edPin mlPin keyId before seed
  have created := raw_create_supported cfg 0 before.1.1.parsedAccepts cells edPin mlPin keyId
    before.1.1.beacons.length before createdAfter typedCreated
  have bundled := raw_bundle_supported cfg 0 createdAfter.1.1.parsedAccepts cells
    before.1.1.beacons.length bytes createdAfter published typedBundled
  have coldView : creationView before = (0, none) := by
    change (initial.state.parsedAccepts, none) = (0, none)
    rw [initialAttempt]
  have metadata := ((bundle_creation_view_simulated cfg cells before.1.1.beacons.length createdAfter
    (.ok (some bytes), published) typedBundled).trans
    (create_creation_view_simulated cfg cells edPin mlPin keyId before
      (.ok (some before.1.1.beacons.length), createdAfter) typedCreated)).trans coldView
  have fits : (TranscriptAuthParts.absSlice bytes).length ≤ Usize.max := by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using bytes.property
  have state := publication_firstRootState initial cells before.1.1.parsedAccepts createdAfter.1.1.parsedAccepts
    edPin mlPin keyId before.1.1.beacons.length createdAfter published
    (some before.1.1.beacons.length, []) (some (TranscriptAuthParts.absSlice bytes), []) initialEmpty created bundled
  have selected := control_raw_publication_pq initial world stop 0 before.1.1.parsedAccepts
    createdAfter.1.1.parsedAccepts edPin mlPin keyId (some before.1.1.beacons.length, [])
    createdAfter published (TranscriptAuthParts.absSlice bytes) [] packet created bundled decoded
  have matching : keys.pqKey = cfg.publicKey := by
    change keys.pqKey = PqxdhHypothesisWitness.zeroKemKey
    exact Option.some.inj (by simpa only [tupleRead, Option.map_some] using selected)
  have roster := congrArg (fun value => value.sessions) image
  change published.1.1.server.sessions = [] at roster
  have pin := congrArg (fun value => value.pin) image
  obtain ⟨ready, after, accepted, stored, binding, rooted, afterPin, afterControl, pending⟩ := control_accept_h_pending_root_supported
    initial controlPrepared world stop packet (cfg.setup.joint.publicKeys seed).ed25519 keys
    identityRead tupleRead matching published state
  have acceptedZero : ((.ok (some 0), [some .root]), after) ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge true cfg.reserveRegistration 0 packet).run published)) := by
    simpa only [roster, List.length_nil] using accepted
  have sessions : after.1.1.server.sessions = [some ready] := by
    simpa only [roster, List.nil_append] using stored
  have inputBytes : TranscriptAuthParts.absSlice
      (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice bytes) fits) =
      TranscriptAuthParts.absSlice bytes := by
    simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice,
      List.map_map, Function.comp_def]
  have ordinal : published.1.1.parsedAccepts = 0 := congrArg Prod.fst metadata
  have exposed : decide (published.1.1.parsedAccepts = cfg.selectedAccept) = true := by
    change decide (published.1.1.parsedAccepts = 0) = true
    rw [ordinal]
    rfl
  have rawSupported := raw_accept_supported cfg 0 published.1.1.parsedAccepts cells
    (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice bytes) fits) packet
    (by rw [inputBytes]; exact decoded) 0 [some .root] published after (by rw [exposed]; exact acceptedZero)
  have receipt := RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.accept_success cfg.setup cfg.checks
    cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge true 0 cfg.reserveRegistration
    packet published ((.ok (some 0), [some .root]), after) 0
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ acceptedZero) rfl
  have invariant := accept_inv_simulated cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge true cfg.reserveRegistration 0 cells packet published
    ((.ok (some 0), [some .root]), after) state.1 acceptedZero
  refine ⟨createdAfter, bytes, published, packet, keys, ready, after, fits, created, ⟨owner, ownerFound, ownerSeed⟩, bundled, metadata, decoded,
    identityRead, tupleRead, size, acceptedZero, rawSupported, sessions, binding.trans pin, rooted, receipt, invariant,
    pending.trans (congrArg (fun actual => actual.binding) pin), ?_⟩
  refine ⟨afterPin.trans pin, afterControl.trans (congrArg (fun value => value.control) image), ?_⟩
  have store := raw_first_phase_server_store cfg cells 0 before.1.1.parsedAccepts
    createdAfter.1.1.parsedAccepts published.1.1.parsedAccepts edPin mlPin keyId before.1.1.beacons.length
    (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice bytes) fits) packet
    (by rw [inputBytes]; exact decoded) before createdAfter published after
    (some before.1.1.beacons.length, []) (some 0, [some .root]) (some (TranscriptAuthParts.absSlice bytes), [])
    created bundled rawSupported
  exact ⟨_, (server_store_render cfg.setup.source root before after store).trans found, vacant⟩

/-- The full same-response physical-prefix predicate also retains the actual current owner's original InitSent pending and scalar. -/
def SeededOwnerBuiltPrefixSupports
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
          RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner ∧ current.identitySeed = seed


section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler

/-- The same physical packet, its own Ready and one original Prepared yield the response-bearing raw Build prefix with all local fields derived internally. -/
theorem physical_prepared_seeded_owner_built_prefix_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ SeededOwnerBuiltPrefixSupports ready.initial direction stop edPin mlPin keyId beaconSeed root := by
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  let : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  obtain ⟨physical, sampled, ready, returned, retained⟩ := physical_seed_support (n := n) serverSeed
  obtain ⟨owned, owners, _sessions, consumed, counter, pinKey, _configured⟩ := control_ready_fields physical ready returned
  have attempt := control_ready_attempt physical ready returned
  obtain ⟨selected, found, vacant⟩ := control_cold_server_fields physical ready returned
    (controlRuntime ready.initial controlPrepared).setup.source root
  have registrationSupport := seeded_bound_build_input_supported ready.initial (controlWorld direction) stop edPin mlPin keyId
    beaconSeed consumed attempt root selected found vacant
  refine ⟨physical, sampled, ready, returned, retained, owners, controlPrepared, ?_, rfl, ?_⟩
  · rw [control_prepare_run, mem_support_pure_iff]
  rcases registrationSupport with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, ⟨owner, ownerFound, ownerSeed⟩, bundled, metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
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
  have ownerPhase := control_prefix_owner_phase ready.initial controlPrepared direction stop root 0
    createdAfter.1.1.parsedAccepts
    (cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())).1.1.beacons.length
    createdAfter published acceptedAfter builtAfter (TranscriptAuthParts.absSlice bytes) packet true
    (.ok (some 0), [some .root]) 0
    (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
    (.ok (some (1#u64, response.encoded))) bundled accepted built
  obtain ⟨sameOwner, currentOwner, beaconPending, oneTime, beforeFound, builtFound, phase, currentMetadata⟩ := ownerPhase
  have same : sameOwner = owner := Option.some.inj (beforeFound.symm.trans ownerFound)
  subst sameOwner
  have currentSeed : currentOwner.identitySeed = beaconSeed :=
    (congrArg (fun actual => actual.identitySeed) currentMetadata).trans ownerSeed
  exact ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled,
    metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted,
    receipt, valid, pending, afterPin, afterControl, selected, found, vacant,
    response.encoded, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, built,
    control_default_raw_build_supported (controlRuntime ready.initial controlPrepared)
      (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
      0 acceptedAfter.1.1.parsedAccepts 0 acceptedAfter builtAfter 1#u64 response.encoded built,
    builtSessions, builtControl, builtPin, owner, currentOwner, beaconPending, oneTime,
    ownerFound, builtFound, phase, currentMetadata, currentSeed⟩

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.seeded_publication_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.seeded_publication_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SeededBuildInputSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SeededBuildInputSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.seeded_bound_build_input_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.seeded_bound_build_input_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SeededOwnerBuiltPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SeededOwnerBuiltPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_seeded_owner_built_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_seeded_owner_built_prefix_supported

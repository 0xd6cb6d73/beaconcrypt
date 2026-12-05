-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSelectedCurrent
/-! Original public H and raw Accept wrappers retain the actual selected root and exact reference capability. Same-cold publication and the actual decoded packet establish the local key and source-state fields internally before those wrappers run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- The actual public H Accept reply carries its exact selected-root observation and retained capability at the full reached state. -/
theorem control_accept_h_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (matching : keys.pqKey = (controlRuntime initial prepared).publicKey)
    (before : StateH n control Unit Unit)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, ((.ok (some before.1.1.server.sessions.length), [some .root]), after) ∈ support
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
          ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
            cfg.challenge true cfg.reserveRegistration 0 packet).run before)) ∧
      after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.1.1.server.pin ∧
      after.1.1.roots ready.reference = .root ∧ after.1.1.server.pin = before.1.1.server.pin ∧
      after.1.1.server.control = before.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, sessions, binding, rooted, observed, pin, current⟩ :=
    control_current_typed_root_supported initial prepared world stop packet identity keys identityRead tupleRead
      matching ([], before) prior
  refine ⟨ready, after.2, ?_, sessions, binding, rooted, pin, current⟩
  rw [accept_h_current_run, support_map]
  refine ⟨(.ok (some before.1.1.server.sessions.length), after), member, ?_⟩
  exact Prod.ext (Prod.ext rfl observed) rfl

/-- The literal raw adapter computes exposure from its actual pre-tick ordinal and retains the same selected-root token, observation and full poststate. -/
theorem control_accept_raw_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (raw : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (matching : keys.pqKey = (controlRuntime initial prepared).publicKey)
    (before : StateH n control Unit Unit)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before)
    (ordinal : before.1.1.parsedAccepts = 0) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, ((some before.1.1.server.sessions.length, [some .root]), after) ∈ support
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
          ((lowH cfg 0 before.1.1.parsedAccepts (.inl (.inr (.accept raw)))).run before)) ∧
      after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.1.1.server.pin ∧
      after.1.1.roots ready.reference = .root ∧ after.1.1.server.pin = before.1.1.server.pin ∧
      after.1.1.server.control = before.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  obtain ⟨ready, after, member, fields⟩ := control_accept_h_root_supported initial prepared world stop
    packet identity keys identityRead tupleRead matching before prior
  have exposed : decide (before.1.1.parsedAccepts = cfg.selectedAccept) = true := by
    change decide (before.1.1.parsedAccepts = 0) = true
    rw [ordinal]
    rfl
  refine ⟨ready, after, ?_, fields⟩
  exact raw_accept_supported cfg 0 before.1.1.parsedAccepts cells raw packet decoded
    before.1.1.server.sessions.length [some .root] before after (by rw [exposed]; exact member)

set_option backward.isDefEq.respectTransparency false in
private theorem publication_frontend
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (cells : QueryImpl CellSpec ProbComp) (parsedCreate parsedBundle : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (owner : Nat)
    (before createdAfter published : StateH n control Unit Unit)
    (createdReply : Option Nat × List (Option Handle)) (bundledReply : Option Pqxdh.Bytes × List (Option Handle)) :
    let cfg := controlRuntime initial controlPrepared
    (createdReply, createdAfter) ∈ support (simulateQ cells
      ((lowH cfg 0 parsedCreate (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) →
    (bundledReply, published) ∈ support (simulateQ cells
      ((lowH cfg 0 parsedBundle (.inl (.inr (.bundle owner)))).run createdAfter)) →
    frontendImage published = frontendImage before := by
  dsimp only
  intro created bundled
  let cfg := controlRuntime initial controlPrepared
  rw [raw_create_run, simulateQ_map, support_map] at created
  obtain ⟨actualCreate, createdMember, createdEq⟩ := created
  have createdImage := create_image cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge edPin mlPin keyId before actualCreate
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ createdMember)
  have first : frontendImage createdAfter = frontendImage before :=
    (congrArg frontendImage (congrArg Prod.snd createdEq)).symm.trans createdImage
  rw [raw_bundle_run, simulateQ_map, support_map] at bundled
  obtain ⟨actualBundle, bundledMember, bundledEq⟩ := bundled
  have bundledImage := bundle_image cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge cfg.writer owner createdAfter actualBundle
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ bundledMember)
  exact ((congrArg frontendImage (congrArg Prod.snd bundledEq)).symm.trans bundledImage).trans first

/-- Same-cold actual raw publication internally supplies every local field needed for the first selected root. -/
theorem publication_firstRootState
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (cells : QueryImpl CellSpec ProbComp) (parsedCreate parsedBundle : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (owner : Nat)
    (createdAfter published : StateH n control Unit Unit)
    (createdReply : Option Nat × List (Option Handle)) (bundledReply : Option Pqxdh.Bytes × List (Option Handle))
    (initialEmpty : initial.state.server.consumed = []) :
    let cfg := controlRuntime initial controlPrepared
    let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
    (createdReply, createdAfter) ∈ support (simulateQ cells
      ((lowH cfg 0 parsedCreate (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) →
    (bundledReply, published) ∈ support (simulateQ cells
      ((lowH cfg 0 parsedBundle (.inl (.inr (.bundle owner)))).run createdAfter)) →
    FirstRootState cfg.setup.hmac published := by
  dsimp only
  intro created bundled
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  have first := raw_create_reference_frame cfg 0 parsedCreate cells edPin mlPin keyId before
    (createdReply, createdAfter) created
  have second := raw_bundle_reference_frame cfg 0 parsedBundle cells owner createdAfter
    (bundledReply, published) bundled
  have references := referenceFrame_trans before createdAfter published first second
  have provider := control_raw_publication_pool initial cells 0 parsedCreate parsedBundle owner edPin mlPin keyId
    createdReply createdAfter published bundledReply created bundled
  have image := publication_frontend initial cells parsedCreate parsedBundle edPin mlPin keyId owner before
    createdAfter published createdReply bundledReply created bundled
  exact ⟨referenceFrame_inv cfg.setup.hmac before published
      (cold_inv cfg.setup.hmac (RegistrationNativeKemServerState.project initial.state, ())) references,
    (congrArg (fun value => value.consumed) image).trans initialEmpty,
    congrArg Prod.snd provider, references.cache, references.reads⟩

/-- One actual cold raw prefix carries the same published packet, selected-root token, immutable receipt and complete sequential states. -/
def SelectedFirstPhaseSupports
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed : PqxdhSecretInputKdf.RootOutput) : Prop :=
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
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
      ([], published) ([some .root], after) 0 ∧ InvW cfg.setup.hmac after

/-- Actual original publication derives the matching key and first-root state internally before the same selected public Accept. -/
theorem publication_selected_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed : PqxdhSecretInputKdf.RootOutput)
    (initialEmpty : initial.state.server.consumed = []) (initialAttempt : initial.state.parsedAccepts = 0) :
    SelectedFirstPhaseSupports initial world stop edPin mlPin keyId seed := by
  dsimp only [SelectedFirstPhaseSupports]
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  have prior := publication_selected_supported initial controlPrepared world stop edPin mlPin keyId seed 0
    initialEmpty initialAttempt
  dsimp only [RawFirstPhaseSupports] at prior
  obtain ⟨createdAfter, bytes, published, packet, keys, _oldReady, _oldObserved, _oldAfter, fits,
    created, bundled, metadata, decoded, identityRead, tupleRead, size, _oldAccepted,
    _oldSessions, _oldBinding, _oldReceipt, _oldInv⟩ := prior
  have state := publication_firstRootState initial cells before.1.1.parsedAccepts createdAfter.1.1.parsedAccepts
    edPin mlPin keyId before.1.1.beacons.length createdAfter published
    (some before.1.1.beacons.length, []) (some (TranscriptAuthParts.absSlice bytes), []) initialEmpty created bundled
  have selected := control_raw_publication_pq initial world stop 0 before.1.1.parsedAccepts
    createdAfter.1.1.parsedAccepts edPin mlPin keyId (some before.1.1.beacons.length, [])
    createdAfter published (TranscriptAuthParts.absSlice bytes) [] packet created bundled decoded
  have matching : keys.pqKey = cfg.publicKey := by
    change keys.pqKey = PqxdhHypothesisWitness.zeroKemKey
    exact Option.some.inj (by simpa only [tupleRead, Option.map_some] using selected)
  have image := publication_frontend initial cells before.1.1.parsedAccepts createdAfter.1.1.parsedAccepts
    edPin mlPin keyId before.1.1.beacons.length before createdAfter published
    (some before.1.1.beacons.length, []) (some (TranscriptAuthParts.absSlice bytes), []) created bundled
  have roster := congrArg (fun value => value.sessions) image
  change published.1.1.server.sessions = [] at roster
  have pin := congrArg (fun value => value.pin) image
  obtain ⟨ready, after, accepted, stored, binding, rooted, _pin, _control⟩ := control_accept_h_root_supported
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
  exact ⟨createdAfter, bytes, published, packet, keys, ready, after, fits, created, bundled, metadata, decoded,
    identityRead, tupleRead, size, acceptedZero, rawSupported, sessions, binding.trans pin, rooted, receipt, invariant⟩

section Physical
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler

/-- One genuine physical packet, its own Ready and the original one Prepared draw internally supply the actual selected-root raw prefix. -/
theorem physical_prepared_selected_root_supported (serverSeed beaconSeed : PqxdhSecretInputKdf.RootOutput)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit control,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ SelectedFirstPhaseSupports ready.initial world stop edPin mlPin keyId beaconSeed := by
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  let : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  obtain ⟨physical, sampled, ready, returned, retained⟩ := physical_seed_support (n := n) serverSeed
  obtain ⟨_owned, owners, _sessions, consumed, _counter, _pin, _configured⟩ := control_ready_fields physical ready returned
  have attempt := control_ready_attempt physical ready returned
  have supported := publication_selected_root_supported ready.initial world stop edPin mlPin keyId beaconSeed consumed attempt
  refine ⟨physical, sampled, ready, returned, retained, owners, controlPrepared, ?_, rfl, supported⟩
  rw [control_prepare_run, mem_support_pure_iff]

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_h_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_h_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_raw_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_raw_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_firstRootState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_firstRootState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SelectedFirstPhaseSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.SelectedFirstPhaseSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_selected_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_selected_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_selected_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_selected_root_supported

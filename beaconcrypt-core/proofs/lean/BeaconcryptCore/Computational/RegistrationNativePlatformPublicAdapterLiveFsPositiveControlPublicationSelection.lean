-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCreationState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup
/-! The same attached physical packet supplies its own initial zero attempt ordinal. Actual sequential Create and Bundle retain that ordinal and the private getter marker before the original raw Accept exposure is computed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit objects serverEd)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
variable {n : Nat}
local notation "raw" => RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
  generator view () 0 0#u64 ()

/-- The same actual supported packet's own Ready has zero parsed Accept attempts by its original constructor finish. -/
theorem control_ready_attempt :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
    ∀ (packet : {value // value ∈ support raw})
      (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source),
      packet.val.1.ready = some ready → ready.initial.state.parsedAccepts = 0 := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  intro packet ready returned
  exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
    generator view views objects ensureInit (serverEd controlHmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml
    () 0 0#u64 () packet ready returned).2

private theorem public_input_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- The actual three raw calls use their reached attempt ordinals, original returned bytes and complete sequential states. -/
def RawFirstPhaseSupports (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed : PqxdhSecretInputKdf.RootOutput) (index : Nat) : Prop :=
    let cfg := controlRuntime initial prepared
    let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
    let impl := CellService.impl cfg.setup.source world stop + CellService.coins
    ∃ createdAfter bytes published input keys ready observed after,
      ∃ fits : (TranscriptAuthParts.absSlice bytes).length ≤ Usize.max,
      ((some before.1.1.beacons.length, []), createdAfter) ∈ support (simulateQ impl
        ((lowH cfg index before.1.1.parsedAccepts (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) ∧
      ((some (TranscriptAuthParts.absSlice bytes), []), published) ∈ support (simulateQ impl
        ((lowH cfg index createdAfter.1.1.parsedAccepts (.inl (.inr (.bundle before.1.1.beacons.length)))).run createdAfter)) ∧
      creationView published = (0, none) ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice bytes) = some input ∧
      PqxdhEd25519EufCma.parseIdentity (absBytes input.identity_key) = some (cfg.setup.joint.publicKeys seed).ed25519 ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate input) = some keys ∧
      (TranscriptAuthParts.absSlice bytes).length = 1490 ∧
      ((some 0, observed), after) ∈ support (simulateQ impl
        ((lowH cfg index published.1.1.parsedAccepts (.inl (.inr (.accept
          (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice bytes) fits))))).run published)) ∧
      after.1.1.server.sessions = [some ready] ∧ ready.agreement.binding.server_pin = before.1.1.server.pin ∧
      RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.TokenReceipt ([], published) (observed, after) 0 ∧
      InvW cfg.setup.hmac after

/-- Original cold constructor facts and actual callback frames derive the selected raw prefix internally. -/
theorem publication_selected_supported (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed : PqxdhSecretInputKdf.RootOutput) (index : Nat)
    (initialEmpty : initial.state.server.consumed = []) (initialAttempt : initial.state.parsedAccepts = 0) :
    RawFirstPhaseSupports initial prepared world stop edPin mlPin keyId seed index := by
  dsimp only [RawFirstPhaseSupports]
  let cfg := controlRuntime initial prepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  let impl := CellService.impl cfg.setup.source world stop + CellService.coins
  have prior := publication_accept_supported initial prepared world stop edPin mlPin keyId seed true index initialEmpty
  dsimp only [FirstPhaseSupports] at prior
  obtain ⟨createdAfter, bytes, published, input, keys, ready, observed, after, created, bundled, decoded, identityRead,
    tupleRead, size, accepted, sessions, binding, receipt, invariant⟩ := prior
  have createdView := create_creation_view_simulated cfg impl edPin mlPin keyId before
    (.ok (some before.1.1.beacons.length), createdAfter) created
  have publishedView := bundle_creation_view_simulated cfg impl before.1.1.beacons.length createdAfter
    (.ok (some bytes), published) bundled
  have coldView : creationView before = (0, none) := by
    change (initial.state.parsedAccepts, none) = (0, none)
    rw [initialAttempt]
  have metadata := (publishedView.trans createdView).trans coldView
  have fits : (TranscriptAuthParts.absSlice bytes).length ≤ Usize.max := by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using bytes.property
  have createdRaw := raw_create_supported cfg index before.1.1.parsedAccepts impl edPin mlPin keyId
    before.1.1.beacons.length before createdAfter created
  have bundledRaw := raw_bundle_supported cfg index createdAfter.1.1.parsedAccepts impl
    before.1.1.beacons.length bytes createdAfter published bundled
  have parsed : published.1.1.parsedAccepts = 0 := congrArg Prod.fst metadata
  have exposure : decide (published.1.1.parsedAccepts = cfg.selectedAccept) = true := by
    change decide (published.1.1.parsedAccepts = 0) = true
    rw [parsed]
    rfl
  have actualRead : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
      (TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext
        (TranscriptAuthParts.absSlice bytes) fits)) = some input := by
    rw [public_input_bytes]
    exact decoded
  have acceptedRaw := raw_accept_supported cfg index published.1.1.parsedAccepts impl
    (RegistrationNativePlatformOrdinarySourceRouting.plaintext (TranscriptAuthParts.absSlice bytes) fits)
    input actualRead 0 observed published after (by rw [exposure]; exact accepted)
  exact ⟨createdAfter, bytes, published, input, keys, ready, observed, after, fits, createdRaw, bundledRaw, metadata,
    decoded, identityRead, tupleRead, size, acceptedRaw, sessions, binding, receipt, invariant⟩

attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler

/-- One genuine physical packet, its own Ready and one original Prepared internally supply the selected raw prefix and all cold facts. -/
theorem physical_prepared_raw_supported (serverSeed beaconSeed : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (index : Nat) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit source,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ RawFirstPhaseSupports ready.initial prepared world stop edPin mlPin keyId beaconSeed index := by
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
  have supported := publication_selected_supported ready.initial controlPrepared world stop edPin mlPin keyId beaconSeed index consumed attempt
  refine ⟨physical, sampled, ready, returned, retained, owners, controlPrepared, ?_, rfl, supported⟩
  rw [control_prepare_run, mem_support_pure_iff]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_attempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_attempt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RawFirstPhaseSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RawFirstPhaseSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_selected_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.publication_selected_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_raw_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_raw_supported

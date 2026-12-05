-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildRun
/-! Typed and raw Build wrappers preserve the literal input conversion, actual observations and complete H poststate. Only the public reply is converted from its original Vec and Rust/optional representation; no state reset or source inverse is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
section Runtime
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- The actual typed Build changes only its Vec reply representation and returns the empty local observation list with the same complete H state. -/
theorem typed_build_h_run (index : Nat) (exposed : Bool) (token : Nat) (application : Option (Slice U8))
    (before : StateH n source P KemSK) :
    (runObservedH (typedH cfg index exposed (.inr (.build token application)))).run before =
      (fun actual => ((RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typedBuildReply actual.1, []), actual.2)) <$>
        ((buildH cfg.setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
          cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
          token application).run before) := by
  simp only [typedH, runObservedH_lift, StateT.run_map, Functor.map_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The literal raw Build keeps its actual application conversion and complete H execution, mapping only the public response and retaining observations. -/
theorem raw_build_h_run (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index parsed token : Nat) (payload : Option (Slice U8)) (before : StateH n source P KemSK) :
    simulateQ cells ((lowH cfg index parsed (.inl (.inr (.build token payload)))).run before) =
      (fun actual => ((RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typedBuildReply actual.1), []), actual.2)) <$>
        simulateQ cells ((buildH cfg.setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
          cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
          token (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_run, typed_build_h_run,
    simulateQ_map, simulateQ_map, Functor.map_map]

set_option backward.isDefEq.respectTransparency false in
/-- A supported actual H Build result maps to the original raw response at the identical reached H state and observation list. -/
theorem raw_build_h_supported (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index parsed token : Nat) (payload : Option (Slice U8)) (before after : StateH n source P KemSK)
    (key : U64) (response : alloc.vec.Vec U8)
    (supported : (.ok (some (key, response)), after) ∈ support (simulateQ cells ((buildH cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
      token (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run before))) :
    ((some (⟨TranscriptAuthParts.absSlice response, key⟩ : PqxdhServerRegistrationPublication.Response), []), after) ∈
      support (simulateQ cells ((lowH cfg index parsed (.inl (.inr (.build token payload)))).run before)) := by
  rw [raw_build_h_run, support_map]
  exact ⟨(.ok (some (key, response)), after), supported, rfl⟩

omit [AdapterSealPrimitive.Operations] in
/-- The literal original one-byte control payload survives the actual raw application conversion as the same source Slice. -/
theorem control_payload_application :
    RegistrationNativeRawAdapter.application
      (some (TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)) =
      some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload := by
  have fits : (TranscriptAuthParts.absSlice RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload).length ≤ Usize.max := by
    simpa only [TranscriptAuthParts.absSlice, List.length_map] using
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload.property
  unfold RegistrationNativeRawAdapter.application
  simp only [Option.getD_some]
  rw [dite_eq_left fits]
  rfl

omit [AdapterSealPrimitive.Operations] in
/-- The original honest client's absent raw application is the same one-byte source payload used by actual H Build. -/
theorem control_default_application :
    RegistrationNativeRawAdapter.application none =
      some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload := by
  have fits : ([0xff] : Pqxdh.Bytes).length ≤ Usize.max := by
    simpa only [RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload, List.length_map] using
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload.property
  unfold RegistrationNativeRawAdapter.application
  simp only [Option.getD_none]
  rw [dite_eq_left fits]
  rfl

/-- The honest client's actual absent-payload raw Build returns the same successful response and complete H poststate as its original one-byte H call. -/
theorem control_default_raw_build_supported (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index parsed token : Nat) (before after : StateH n source P KemSK)
    (key : U64) (response : alloc.vec.Vec U8)
    (supported : (.ok (some (key, response)), after) ∈ support (simulateQ cells ((buildH cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
      token (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)).run before))) :
    ((some (⟨TranscriptAuthParts.absSlice response, key⟩ : PqxdhServerRegistrationPublication.Response), []), after) ∈
      support (simulateQ cells ((lowH cfg index parsed (.inl (.inr (.build token none)))).run before)) := by
  exact raw_build_h_supported cfg cells index parsed token none before after key response
    (by simpa only [Option.map_none, control_default_application] using supported)

end Runtime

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
variable {n : Nat}

/-- One actual cold raw prefix carries the same published packet, selected-root token, immutable receipt and complete sequential states. -/
def RawBuiltPrefixSupports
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
        ((some (⟨TranscriptAuthParts.absSlice response, 1#u64⟩ : PqxdhServerRegistrationPublication.Response), []), built) ∈
          support (simulateQ cells ((lowH cfg 0 after.1.1.parsedAccepts (.inl (.inr (.build 0 none)))).run after)) ∧
        built.1.1.server.sessions = [none] ∧ built.1.1.server.control = ⟨1#u64⟩ ∧
        built.1.1.server.pin = after.1.1.server.pin

/-- The original physical startup and one original preparation draw supply the same raw registration prefix and actual one-use H Build, without caller admission fields. -/
theorem physical_prepared_raw_built_prefix_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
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
          prepared = controlPrepared ∧ RawBuiltPrefixSupports ready.initial direction stop edPin mlPin keyId beaconSeed root := by
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  let : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  obtain ⟨physical, sampled, ready, returned, retained, owners, prepared, preparedSupport, preparedEq, builtSupport⟩ :=
    physical_prepared_built_prefix_supported (n := n) serverSeed beaconSeed root direction stop edPin mlPin keyId
  refine ⟨physical, sampled, ready, returned, retained, owners, prepared, preparedSupport, preparedEq, ?_⟩
  rcases builtSupport with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, built, builtSessions, builtControl, builtPin⟩
  refine ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled,
    metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted,
    receipt, valid, pending, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, built, ?_, builtSessions, builtControl, builtPin⟩
  exact control_default_raw_build_supported (controlRuntime ready.initial controlPrepared)
    (CellService.impl (controlRuntime ready.initial controlPrepared).setup.source (controlWorld direction) stop + CellService.coins)
    0 acceptedAfter.1.1.parsedAccepts 0 acceptedAfter builtAfter 1#u64 response built

end Physical

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_build_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_build_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_build_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_build_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_build_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_build_h_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_payload_application' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_payload_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_default_application' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_default_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_default_raw_build_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_default_raw_build_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RawBuiltPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.RawBuiltPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_raw_built_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_raw_built_prefix_supported

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconBuild
/-! The same actual raw publication and one-use Build prefix retains its original Beacon InitSent pending value and one-time scalar. Raw reply maps do not select a different H execution, and subsequent Server effects retain the complete current owner list. -/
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

set_option backward.isDefEq.respectTransparency false in
/-- A successful raw Bundle has one exact H success preimage with those same bytes and complete reached state. -/
theorem raw_bundle_success_preimage (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index parsed owner : Nat) (before after : StateH n source P KemSK) (bytes : Pqxdh.Bytes)
    (supported : ((some bytes, []), after) ∈ support (simulateQ impl
      ((lowH cfg index parsed (.inl (.inr (.bundle owner)))).run before))) :
    ∃ raw : alloc.vec.Vec U8, TranscriptAuthParts.absSlice raw = bytes ∧
      (.ok (some raw), after) ∈ support (simulateQ impl
        ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge cfg.writer owner).run before)) := by
  rw [raw_bundle_run, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  have returned := congrArg (fun point => point.1.1) same
  have state := congrArg Prod.snd same
  cases reply : actual.1 with
  | fail error => simp only [reply, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformBundleEncodingMap.optional] at returned; cases returned
  | div => simp only [reply, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformBundleEncodingMap.optional] at returned; cases returned
  | ok value => cases value with
    | none => simp only [reply, RegistrationNativeRawAdapter.resultOption,
        RegistrationNativePlatformBundleEncodingMap.optional, Option.map_none] at returned; cases returned
    | some raw =>
      refine ⟨raw, ?_, ?_⟩
      · exact Option.some.inj (by simpa only [reply, RegistrationNativeRawAdapter.resultOption,
          RegistrationNativePlatformBundleEncodingMap.optional, Option.map_some] using returned.symm)
      · have actualEq : (.ok (some raw), after) = actual := Prod.ext reply.symm state
        rw [actualEq]
        exact called

end Runtime

section Control
variable {n : Nat}
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
/-- The same supported raw publication keeps its actual InitSent owner through every reached Accept and Build result, including all effects and failures. -/
theorem control_prefix_owner_phase
    (initial : RegistrationNativeExperiment.Initial n Unit controlSource)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (root : PqxdhSecretInputKdf.RootOutput) (index parsed ownerIndex : Nat)
    (before published accepted built : StateH n controlSource Unit Unit) (bytes : Pqxdh.Bytes)
    (packet : registration.InitPacket) (exposed : Bool)
    (acceptReply : RustM (Option Nat) × List (Option CellService.Handle))
    (token : Nat) (application : Option (Slice U8)) (buildReply : RustM (Option (U64 × alloc.vec.Vec U8))) :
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
    ∃ (owner current : RegistrationNativeBeaconFrontend.Owner controlSource)
      (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      before.1.1.beacons[ownerIndex]? = some owner ∧ built.1.1.beacons[ownerIndex]? = some current ∧
      current.phase = .initSent pending oneTime ∧
      RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner := by
  dsimp only
  intro bundled acceptSupported buildSupported
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  obtain ⟨raw, _sameBytes, rawSupported⟩ := raw_bundle_success_preimage cfg cells index parsed ownerIndex before published bytes bundled
  obtain ⟨owner, current, pending, oneTime, beforeFound, afterFound, phase, metadata⟩ :=
    bundle_h_phase controlTag controlHmac cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey
      cfg.challenge (controlWorld direction) stop ownerIndex before published raw rawSupported
  have acceptedFrame := accept_interpreted_beacons cfg exposed index packet cells published (acceptReply, accepted) acceptSupported
  have builtFrame := build_beacons cfg (controlWorld direction) stop root token application accepted (buildReply, built) buildSupported
  refine ⟨owner, current, pending, oneTime, beforeFound, ?_, phase, metadata⟩
  change (beaconsH built)[ownerIndex]? = some current
  rw [builtFrame, acceptedFrame]
  exact afterFound
/-- The full same-response physical-prefix predicate also retains the actual current owner's original InitSent pending and scalar. -/
def OwnerBuiltPrefixSupports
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
    after.1.1.server.pin = before.1.1.server.pin ∧ after.1.1.server.control = before.1.1.server.control ∧
    ∃ selected, (projW cfg.setup.source root after).1.1.1.server.world.world.1.server = some selected ∧
      (∀ key, selected.records.server.peers key = none) ∧
      ∃ (response : alloc.vec.Vec U8) (built : StateH n controlSource Unit Unit)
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
        ∃ (owner current : RegistrationNativeBeaconFrontend.Owner controlSource)
          (beaconPending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
          createdAfter.1.1.beacons[before.1.1.beacons.length]? = some owner ∧
          built.1.1.beacons[before.1.1.beacons.length]? = some current ∧
          current.phase = .initSent beaconPending oneTime ∧
          RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner

/-- The exact raw publication, selected Accept and Build already present in one prefix internally supply its current owner receipt. -/
theorem response_built_owner_phase
    (initial : RegistrationNativeExperiment.Initial n Unit controlSource)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (seed root : PqxdhSecretInputKdf.RootOutput)
    (supported : ResponseBuiltPrefixSupports initial direction stop edPin mlPin keyId seed root) :
    OwnerBuiltPrefixSupports initial direction stop edPin mlPin keyId seed root := by
  let cfg := controlRuntime initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())
  rcases supported with ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits,
    created, bundled, metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted,
    sessions, binding, rooted, receipt, valid, pending, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, built, rawBuilt,
    builtSessions, builtControl, builtPin⟩
  have ownerPhase := control_prefix_owner_phase initial controlPrepared direction stop root 0
    createdAfter.1.1.parsedAccepts before.1.1.beacons.length createdAfter published acceptedAfter builtAfter
    (TranscriptAuthParts.absSlice bytes) packet true (.ok (some 0), [some .root]) 0
    (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
    (.ok (some (1#u64, response))) bundled accepted built
  exact ⟨createdAfter, bytes, published, packet, keys, token, acceptedAfter, fits, created, bundled,
    metadata, decoded, identityRead, tupleRead, size, accepted, rawAccepted, sessions, binding, rooted,
    receipt, valid, pending, afterPin, afterControl, selected, found, vacant,
    response, builtAfter, descriptor, candidate, app, descriptorPin, responseFields, built, rawBuilt,
    builtSessions, builtControl, builtPin, ownerPhase⟩

attribute [local instance]
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler

/-- One original physical packet, its own Ready and one original Prepared provide the same complete raw prefix and actual InitSent owner without caller fields. -/
theorem physical_prepared_owner_built_prefix_supported (serverSeed beaconSeed root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    ∃ physical ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit controlSource,
        physical.val.1.ready = some ready ∧ ready.initial.created.seed = serverSeed ∧ ready.initial.state.beacons = [] ∧
        ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare
            (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
            controlBudget.create controlTarget.2),
          prepared = controlPrepared ∧ OwnerBuiltPrefixSupports ready.initial direction stop edPin mlPin keyId beaconSeed root := by
  obtain ⟨physical, sampled, ready, returned, retained, owners, prepared, preparedSupport, preparedEq, prefixSupport⟩ :=
    physical_prepared_response_built_prefix_supported (n := n) serverSeed beaconSeed root direction stop edPin mlPin keyId
  exact ⟨physical, sampled, ready, returned, retained, owners, prepared, preparedSupport, preparedEq,
    response_built_owner_phase ready.initial direction stop edPin mlPin keyId beaconSeed root prefixSupport⟩

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_success_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_success_preimage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_owner_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_owner_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.OwnerBuiltPrefixSupports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.OwnerBuiltPrefixSupports

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.response_built_owner_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.response_built_owner_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_owner_built_prefix_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_prepared_owner_built_prefix_supported

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPinnedPublication
/-! Actual Bundle's current InitSent scalar and immutable owner fields determine the same published unsigned tuple. The receipt follows the original outgoing byte publication and current-owner update, without inverting any public key or discarding signing history. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativeBeaconFrontend
section Free
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK I : Type} {base : OracleSpec I}

/-- The exact same free Bundle bytes retain the original one-time scalar and current owner's prekey/KEM fields at its real InitSent publication. -/
theorem free_bundle_current_tuple (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owners afterOwners : State source)
    (environment afterEnvironment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (bytes : Pqxdh.Bytes)
    (supported : ((.ok (some bytes), afterOwners), afterEnvironment) ∈ support
      (((bundle (n := n) setup source RegistrationNativeConcreteCodec.wire index).run owners).run environment)) :
    ∃ (current : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      afterOwners[index]? = some current ∧ current.phase = .initSent pending oneTime ∧
      (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) bytes).bind
        PqxdhDeploymentPublishedTuple.candidateTuple = some
          ⟨PqxdhPhase2InputBytes.word current.prekeyPublic,
            PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)), current.kemPublic⟩ := by
  obtain ⟨owner, signed, oneTime, published, duringOwners, outgoingOwners, duringEnvironment, outgoingEnvironment,
      _found, _sameOwners, called, encoded, signedFound, metadata, stored⟩ :=
    bundle_free_phase setup RegistrationNativeConcreteCodec.wire index owners environment bytes afterOwners afterEnvironment supported
  have original := RegistrationNativeBeaconPublication.nested_support source
    (outgoing (n := n) setup source index owner)
    (RegistrationBeaconInitExecutor.begin RegistrationNativeConcreteCodec.wire.encodeInit ⟨owner.pin.binding⟩ (inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
    duringOwners outgoingOwners duringEnvironment outgoingEnvironment (.ok (.Ok published)) called
  have tuple := concrete_begin_tuple ⟨owner.pin.binding⟩ (inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published original
  rw [encoded] at tuple
  simp only [inputs, RegistrationNativeBeaconPublication.pq_key] at tuple
  have prekey : signed.prekeyPublic = owner.prekeyPublic := congrArg (fun value => value.prekeyPublic) metadata
  have kem : signed.kemPublic = owner.kemPublic := congrArg (fun value => value.kemPublic) metadata
  refine ⟨{signed with phase := .initSent published.pending oneTime}, published.pending, oneTime, ?_, rfl, ?_⟩
  · rw [stored]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp signedFound).1
  · simpa only [prekey, kem] using tuple

end Free

section Control
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
local notation "source" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat}

/-- Every actual H Bundle success associates its same published bytes with the current stored owner's original one-time scalar and unsigned tuple. -/
theorem control_bundle_current_tuple
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (index : Nat) (before after : StateH n source Unit Unit) (bytes : alloc.vec.Vec U8)
    (supported : (.ok (some bytes), after) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial prepared).setup.source world stop + CellService.coins)
      ((bundleH (controlRuntime initial prepared).setup (controlRuntime initial prepared).checks
        (controlRuntime initial prepared).representation (controlRuntime initial prepared).created
        (controlRuntime initial prepared).selected (controlRuntime initial prepared).pairs
        (controlRuntime initial prepared).publicKey (controlRuntime initial prepared).challenge
        (controlRuntime initial prepared).writer index).run before))) :
    let cfg := controlRuntime initial prepared
    ∃ (current : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      after.1.1.beacons[index]? = some current ∧ current.phase = .initSent pending oneTime ∧
      (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
        (TranscriptAuthParts.absSlice bytes)).bind PqxdhDeploymentPublishedTuple.candidateTuple = some
          ⟨PqxdhPhase2InputBytes.word current.prekeyPublic,
            PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey oneTime)), current.kemPublic⟩ := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ownersAfter, environmentAfter, reached, rejoined, original⟩ := bundle_free_supported
    controlTag controlHmac cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    world stop index before (.ok (some bytes), after) supported
  have original' : ((.ok (some (TranscriptAuthParts.absSlice bytes)), ownersAfter), environmentAfter) ∈ support
      (((bundle (n := n) (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
        source RegistrationNativeConcreteCodec.wire index).run (maskNativeH before.1.1).beacons).run
          (envPartH (maskNativeH before.1.1).server.world)) := by
    simpa only [RegistrationNativePlatformBundleEncodingMap.optional, Option.map_some] using original
  obtain ⟨current, pending, oneTime, found, phase, tuple⟩ := free_bundle_current_tuple
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
    index (maskNativeH before.1.1).beacons ownersAfter
    (envPartH (maskNativeH before.1.1).server.world) environmentAfter (TranscriptAuthParts.absSlice bytes) original'
  refine ⟨current, pending, oneTime, ?_, phase, tuple⟩
  change after = _ at rejoined
  rw [rejoined]
  exact found

/-- The original decoded tuple remains attached to the exact current InitSent scalar through the same actual raw publication, Accept and Build states. -/
theorem control_prefix_current_tuple
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (root : PqxdhSecretInputKdf.RootOutput) (index parsed ownerIndex : Nat)
    (before published accepted built : StateH n source Unit Unit) (bytes : Pqxdh.Bytes)
    (packet : registration.InitPacket) (exposed : Bool)
    (acceptReply : RustM (Option Nat) × List (Option CellService.Handle))
    (token : Nat) (application : Option (Slice U8)) (buildReply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (current : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (found : built.1.1.beacons[ownerIndex]? = some current) (phase : current.phase = .initSent pending oneTime)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys) :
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
    keys = ⟨PqxdhPhase2InputBytes.word current.prekeyPublic,
      PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey oneTime)), current.kemPublic⟩ := by
  dsimp only
  intro bundled acceptSupported buildSupported
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  obtain ⟨raw, sameBytes, rawSupported⟩ := raw_bundle_success_preimage cfg cells index parsed ownerIndex before published bytes bundled
  obtain ⟨actual, actualPending, actualOneTime, actualFound, actualPhase, tuple⟩ :=
    control_bundle_current_tuple initial prepared (controlWorld direction) stop ownerIndex before published raw rawSupported
  have acceptedFrame := accept_interpreted_beacons cfg exposed index packet cells published (acceptReply, accepted) acceptSupported
  have builtFrame := build_beacons cfg (controlWorld direction) stop root token application accepted (buildReply, built) buildSupported
  have reached : built.1.1.beacons[ownerIndex]? = some actual := by
    change (beaconsH built)[ownerIndex]? = some actual
    rw [builtFrame, acceptedFrame]
    exact actualFound
  have same : actual = current := Option.some.inj (reached.symm.trans found)
  subst actual
  have phases : Phase.initSent actualPending actualOneTime = .initSent pending oneTime := actualPhase.symm.trans phase
  cases phases
  rw [sameBytes] at tuple
  have candidate : PqxdhDeploymentTranscript.candidateOf
      (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire) bytes =
      some (RegistrationRootInput.candidate packet) := by
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, decoded, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [candidate, Option.bind_some, tupleRead] at tuple
  exact Option.some.inj tuple

/-- The same actual cold Create supplies the source public prekey from its saved scalar at the structural appended slot. -/
theorem control_created_owner_prekey_public
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (reply : Option Nat × List (Option CellService.Handle))
    (after : StateH n source Unit Unit) (owner : Owner source)
    (supported : (reply, after) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsed
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
          (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (found : after.1.1.beacons[(cold (KemSK := Unit)
      (RegistrationNativeKemServerState.project initial.state, ())).1.1.beacons.length]? = some owner) :
    owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((controlRuntime initial controlPrepared).setup.dh.publicKey owner.prekeyScalar) := by
  obtain ⟨_reply, ⟨identity, scalar, worldOwner, owners⟩, _provider⟩ :=
    control_raw_create_pool initial impl index parsed edPin mlPin keyId (reply, after) supported
  rw [owners, List.getElem?_concat_length] at found
  have same := Option.some.inj found
  rw [← same]
  rfl

/-- Current owner metadata retains that same prekey/scalar relation without recovering the scalar from public bytes. -/
theorem control_current_owner_prekey_public
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (impl : QueryImpl CellSpec ProbComp) (index parsed : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (reply : Option Nat × List (Option CellService.Handle))
    (after : StateH n source Unit Unit) (owner current : Owner source)
    (supported : (reply, after) ∈ support (simulateQ impl
      ((lowH (controlRuntime initial controlPrepared) index parsed
        (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run
          (cold (KemSK := Unit) (RegistrationNativeKemServerState.project initial.state, ())))))
    (found : after.1.1.beacons[(cold (KemSK := Unit)
      (RegistrationNativeKemServerState.project initial.state, ())).1.1.beacons.length]? = some owner)
    (metadata : RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner) :
    current.prekeyPublic = PqxdhRootTableInitialization.rootArray ((controlRuntime initial controlPrepared).setup.dh.publicKey current.prekeyScalar) := by
  have publicField : current.prekeyPublic = owner.prekeyPublic := congrArg (fun value => value.prekeyPublic) metadata
  have scalarField : current.prekeyScalar = owner.prekeyScalar := congrArg (fun value => value.prekeyScalar) metadata
  rw [publicField, scalarField]
  exact control_created_owner_prekey_public initial impl index parsed edPin mlPin keyId reply after owner supported found

end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_current_tuple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_current_tuple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_current_tuple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_current_tuple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_current_tuple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_current_tuple

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_prekey_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_created_owner_prekey_public

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_owner_prekey_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_owner_prekey_public

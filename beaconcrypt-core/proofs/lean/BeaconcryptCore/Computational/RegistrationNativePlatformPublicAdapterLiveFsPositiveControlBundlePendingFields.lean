-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconPreparedEntry
import BeaconcryptCore.Computational.RegistrationBeaconInitPinSource
/-! The same actual successful Bundle retains its pending control and current owner's pin through original signing history and phase publication. The fields follow forward from the literal outgoing support; no public-byte inverse or additional source promise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativeBeaconFrontend
section Free
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK I : Type} {base : OracleSpec I}

/-- The stored current owner and same pending value satisfy both original begin coherence and retention of that owner's whole binding coordinate. -/
theorem free_bundle_pending_fields (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owners afterOwners : State source)
    (environment afterEnvironment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (bytes : Pqxdh.Bytes)
    (supported : ((.ok (some bytes), afterOwners), afterEnvironment) ∈ support
      (((bundle (n := n) setup source wire index).run owners).run environment)) :
    ∃ (current : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      afterOwners[index]? = some current ∧ current.phase = .initSent pending oneTime ∧
      pending.control.expected_server_binding = pending.binding.server_pin.binding ∧
      pending.control.expected_server_binding = current.pin.binding := by
  obtain ⟨owner, signed, oneTime, published, duringOwners, outgoingOwners, duringEnvironment, outgoingEnvironment,
      _found, _sameOwners, called, _encoded, signedFound, metadata, stored⟩ :=
    bundle_free_phase setup wire index owners environment bytes afterOwners afterEnvironment supported
  have original := RegistrationNativeBeaconPublication.nested_support source
    (outgoing (n := n) setup source index owner)
    (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
    duringOwners outgoingOwners duringEnvironment outgoingEnvironment (.ok (.Ok published)) called
  have coherent := RegistrationBeaconInitExecutor.begin_coherent wire.encodeInit ⟨owner.pin.binding⟩
    (inputs setup owner) ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published original
  have expected := RegistrationBeaconInitPinSource.begin_coherent wire.encodeInit ⟨owner.pin.binding⟩
    (inputs setup owner) ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published original
  have pin : signed.pin = owner.pin := congrArg (fun value => value.pin) metadata
  refine ⟨{signed with phase := .initSent published.pending oneTime}, published.pending, oneTime, ?_, rfl, coherent, ?_⟩
  · rw [stored]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp signedFound).1
  · exact expected.trans (congrArg (fun value => value.binding) pin).symm

end Free

section Control
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
local notation "source" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
variable {n : Nat}

/-- Actual H Bundle success supplies coherent pending fields at its actual reached current owner in every fixed World and stop schedule. -/
theorem control_bundle_pending_fields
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
    ∃ (current : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      after.1.1.beacons[index]? = some current ∧ current.phase = .initSent pending oneTime ∧
      pending.control.expected_server_binding = pending.binding.server_pin.binding ∧
      pending.control.expected_server_binding = current.pin.binding := by
  let cfg := controlRuntime initial prepared
  obtain ⟨ownersAfter, environmentAfter, reached, rejoined, original⟩ := bundle_free_supported
    controlTag controlHmac cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    world stop index before (.ok (some bytes), after) supported
  have original' : ((.ok (some (TranscriptAuthParts.absSlice bytes)), ownersAfter), environmentAfter) ∈ support
      (((bundle (n := n) (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
        source RegistrationNativeConcreteCodec.wire index).run (maskNativeH before.1.1).beacons).run
          (envPartH (maskNativeH before.1.1).server.world)) := by
    simpa only [RegistrationNativePlatformBundleEncodingMap.optional, Option.map_some] using original
  obtain ⟨current, pending, oneTime, found, phase, coherent, expected⟩ := free_bundle_pending_fields
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
    RegistrationNativeConcreteCodec.wire index (maskNativeH before.1.1).beacons ownersAfter
    (envPartH (maskNativeH before.1.1).server.world) environmentAfter (TranscriptAuthParts.absSlice bytes) original'
  refine ⟨current, pending, oneTime, ?_, phase, coherent, expected⟩
  change after = _ at rejoined
  rw [rejoined]
  exact found

/-- The same actual raw publication, Accept and one-use Build carry their original coherent pending fields to the reached current owner, including every non-owner effect and all callback outcomes. -/
theorem control_prefix_pending_fields
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (root : PqxdhSecretInputKdf.RootOutput) (index parsed ownerIndex : Nat)
    (before published accepted built : StateH n source Unit Unit) (bytes : Pqxdh.Bytes)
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
    ∃ (current : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      built.1.1.beacons[ownerIndex]? = some current ∧ current.phase = .initSent pending oneTime ∧
      pending.control.expected_server_binding = pending.binding.server_pin.binding ∧
      pending.control.expected_server_binding = current.pin.binding := by
  dsimp only
  intro bundled acceptSupported buildSupported
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  obtain ⟨raw, _sameBytes, rawSupported⟩ := raw_bundle_success_preimage cfg cells index parsed ownerIndex before published bytes bundled
  obtain ⟨current, pending, oneTime, found, phase, coherent, expected⟩ :=
    control_bundle_pending_fields initial prepared (controlWorld direction) stop ownerIndex before published raw rawSupported
  have acceptedFrame := accept_interpreted_beacons cfg exposed index packet cells published (acceptReply, accepted) acceptSupported
  have builtFrame := build_beacons cfg (controlWorld direction) stop root token application accepted (buildReply, built) buildSupported
  refine ⟨current, pending, oneTime, ?_, phase, coherent, expected⟩
  change (beaconsH built)[ownerIndex]? = some current
  rw [builtFrame, acceptedFrame]
  exact found

end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_pending_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_pending_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_pending_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_pending_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_pending_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_pending_fields

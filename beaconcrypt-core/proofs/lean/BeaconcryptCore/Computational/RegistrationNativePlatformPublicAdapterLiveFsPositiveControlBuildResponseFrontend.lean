-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildResponse
/-! The actual frontend response, its parser view and installed source-rendered peer remain tied to one service execution. Token clearing, occupancy and AD effects are retained rather than replaced by a successful SDK run. -/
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

/-- One returned byte vector has its actual publisher view and same installed rendered sequence-one kernel. -/
def BuildResponseFields (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source P KemSK) : Prop :=
  ∃ (kernel : KernelH) (completed : registration.ServerResponseHash)
    (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
    (view : registration.SignedResponseView) (current : PqxdhRecordLiftWorld.Server),
    ∃ peer,
    bytes = published.encoded ∧
    kernel.control.send_sequence = 1#u64 ∧ kernel.control.receive_sequence = 0#u64 ∧
    kernel.send_chain = (.serverToBeacon, .lineage 1) ∧ kernel.receive_chain = (.beaconToServer, .lineage 0) ∧
    completed.candidate = descriptor.candidate ∧ completed.binding = descriptor.binding ∧
    completed.ciphertext.val.length = 89 ∧
    published.binding = RegistrationPublication.completedBinding descriptor.binding descriptor.candidate.key_id ∧
    published.control = descriptor.candidate.next_state ∧
    RegistrationNativePlatformConcreteSource.wire.encodeResponse view = .Some (TranscriptAuthParts.absSlice bytes) ∧
    RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed view ∧
    RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
      (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket view) ∧
    (projW crypto root after).1.1.1.server.world.world.1.server = some current ∧
    current.records.server.peers published.binding.assigned_key_id = some peer ∧
    peer.kernel = renderKernel crypto root kernel

/-- Response provenance survives an exact whole-store frame, while unrelated reached state may change. -/
theorem build_response_fields_store (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (before after : StateH n source P KemSK)
    (store : serverStoreH after = serverStoreH before)
    (fields : BuildResponseFields crypto root descriptor bytes before) :
    BuildResponseFields crypto root descriptor bytes after := by
  obtain ⟨kernel, completed, published, view, current, peer, bytesEq, sending, receiving,
    sendChain, receiveChain, candidate, binding, length, fullBinding, fullControl,
    encoded, viewFields, decoded, found, installed, peerKernel⟩ := fields
  exact ⟨kernel, completed, published, view, current, peer, bytesEq, sending, receiving,
    sendChain, receiveChain, candidate, binding, length, fullBinding, fullControl,
    encoded, viewFields, decoded, (server_store_render crypto root before after store).trans found,
    installed, peerKernel⟩

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source

/-- The existing actual vacant path and its same service result determine the returned response view and installed rendered peer. -/
theorem control_occupancy_response_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential) (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState) (next : U64) (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (one : application.val.length = 1)
    (samePin : ready.agreement.binding.server_pin = pin)
    (sameBinding : ready.agreement.pending.server_binding = pin.binding)
    (pinKey : pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok next))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers next = none)
    (rooted : before.1.1.roots ready.reference = .root) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    let service := buildServiceH (n := n) cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ∃ (descriptor : RegistrationBoundKeySchedule.PublicInitial) (published : peer.PublishedPeer (alloc.vec.Vec U8))
      (after : StateH n control Unit Unit),
      descriptor.candidate = completionCandidate current next ready.agreement.pending pin.binding ∧
      descriptor.application = application ∧ descriptor.binding.server_pin = pin ∧
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      BuildResponseFields cfg.setup.source root descriptor published.encoded after ∧
      ((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩ }), after) ∈ support (simulateQ cells
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
          (fun request => StateT.lift (adHashH request)) (StateT.lift (platformWorkH cfg.reservePeer))
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
          current ⟨current, pin, ready, application, next⟩ false).run front).run before)) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  obtain ⟨ad, descriptor, hashAfter, published, after, candidate, binding, app,
      descriptorCandidate, descriptorApp, descriptorPin, derived, serviced, publishedControl, publishedId, completed⟩ :=
    control_after_occupancy_supported initial prepared owned root direction stop current next pin ready application
      one samePin sameBinding pinKey allocated front before selected found vacant rooted
  obtain ⟨_actual, _returned, _candidate, _application, _pin, frame, store, _image⟩ :=
    ad_derive_supported cells ad before (.ok (.Ok descriptor), hashAfter) derived
  obtain ⟨pending, hashed, publication, view, currentPeer, reply, _pendingState, sending, receiving,
      sendChain, receiveChain, hashedCandidate, hashedBinding, length, keptKernel, fullBinding, fullControl,
      encoded, fields, decoded, foundCurrent, installed⟩ :=
    control_build_service_response initial prepared owned root direction stop current ready.reference descriptor
      (by simpa only [descriptorApp] using one)
      (by simpa only [descriptorPin] using pinKey)
      (by simpa only [descriptorCandidate, candidate, completionCandidate] using allocated)
      (by simp only [descriptorCandidate, candidate, completionCandidate])
      hashAfter selected ((server_store_render cfg.setup.source root before hashAfter store).trans found)
      (by simpa only [descriptorCandidate, candidate, completionCandidate] using vacant)
      (by rw [frame.roots, rooted]) (.ok (.Ok published), after) serviced
  have returned : published = ⟨publication.control, publication.binding.assigned_key_id, publication.encoded⟩ := by
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using reply
  have bytesEq := congrArg peer.PublishedPeer.encoded returned
  refine ⟨descriptor, published, after, descriptorCandidate.trans candidate, descriptorApp,
    descriptorPin, publishedControl, publishedId, ?_, completed⟩
  exact ⟨pending.kernel, hashed, publication, view, currentPeer, _, bytesEq,
    sending, receiving, sendChain, receiveChain, hashedCandidate, hashedBinding, length,
    fullBinding, fullControl, by simpa only [bytesEq] using encoded, fields,
    by simpa only [bytesEq] using decoded, foundCurrent, installed, keptKernel⟩


/-- The real pin, size and occupancy stages retain the same response cut through their actual reached base state. -/
theorem control_frontend_complete_response_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential) (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (next : U64) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (one : application.val.length = 1)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (samePin : ready.agreement.binding.server_pin = front.pin)
    (sameBinding : ready.agreement.pending.server_binding = front.pin.binding)
    (pinKey : front.pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id front.control = .ok (.Ok next))
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers next = none)
    (rooted : before.1.1.roots ready.reference = .root) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    let service := buildServiceH (n := n) cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ∃ (descriptor : RegistrationBoundKeySchedule.PublicInitial)
      (published : peer.PublishedPeer (alloc.vec.Vec U8)) (after : StateH n control Unit Unit),
      descriptor.candidate = completionCandidate front.control next ready.agreement.pending front.pin.binding ∧
      descriptor.application = application ∧ descriptor.binding.server_pin = front.pin ∧
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      BuildResponseFields cfg.setup.source root descriptor published.encoded after ∧
      ((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩ }), after) ∈ support (simulateQ cells
        (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
          (platformWorkH cfg.reservePeer) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
          service ready application).run front).run before)) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  let service := buildServiceH (n := n) cfg.setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
    cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
  obtain ⟨descriptor, published, after, candidate, descriptorApp, descriptorPin,
      publishedControl, publishedId, fields, completed⟩ :=
    control_occupancy_response_supported initial prepared owned root direction stop front.control next front.pin ready application
      one samePin sameBinding pinKey allocated front (buildPresenceAfter before) selected
      ((server_store_render cfg.setup.source root before (buildPresenceAfter before)
        (presence_after_fields before).2.1).trans found) vacant
      (by rw [(presence_after_fields before).1.roots, rooted])
  refine ⟨descriptor, published, after, candidate, descriptorApp, descriptorPin,
    publishedControl, publishedId, fields, ?_⟩
  rw [frontend_pin_run]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin,
    lookup_begin_at front.control next front.pin ready application allocated,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlPreflight.one application one next,
    ↓reduceIte, StateT.run_bind, simulateQ_bind, frontend_lift_run]
  rw [peer_present_run, source_peer_absent cfg.setup.source root before next selected found vacant]
  simpa only [map_pure, pure_bind] using completed


/-- The original take clears the sole token before the same response-producing frontend execution. -/
theorem control_frontend_build_zero_response_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential) (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (next : U64) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (one : application.val.length = 1)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (roster : front.sessions = [some ready])
    (samePin : ready.agreement.binding.server_pin = front.pin)
    (sameBinding : ready.agreement.pending.server_binding = front.pin.binding)
    (pinKey : front.pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id front.control = .ok (.Ok next))
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers next = none)
    (rooted : before.1.1.roots ready.reference = .root) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    let service := buildServiceH (n := n) cfg.setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
      cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
    ∃ (descriptor : RegistrationBoundKeySchedule.PublicInitial)
      (published : peer.PublishedPeer (alloc.vec.Vec U8)) (after : StateH n control Unit Unit),
      descriptor.candidate = completionCandidate front.control next ready.agreement.pending front.pin.binding ∧
      descriptor.application = application ∧ descriptor.binding.server_pin = front.pin ∧
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      BuildResponseFields cfg.setup.source root descriptor published.encoded after ∧
      ((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩, sessions := [none] }), after) ∈ support
        (simulateQ cells (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
          adHashH pinSelectionH (platformWorkH cfg.reservePeer)
          (fun key => worldWorkH (effectsH (.inr (.peerPresent key)))) service 0 (some application)).run front).run before)) := by
  dsimp only
  rw [frontend_take_zero_run (controlRuntime initial prepared) ready application front roster before]
  exact control_frontend_complete_response_supported initial prepared owned root direction stop next ready application one
    { front with sessions := [none] } samePin sameBinding pinKey allocated before selected found vacant rooted

/-- Actual H Build rejoins this same response provenance onto the full reached state with its original masks and consumed roster. -/
theorem control_build_h_response_supported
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
    ∃ (descriptor : RegistrationBoundKeySchedule.PublicInitial)
      (published : peer.PublishedPeer (alloc.vec.Vec U8)) (after : StateH n control Unit Unit),
      descriptor.candidate = completionCandidate before.1.1.server.control next ready.agreement.pending before.1.1.server.pin.binding ∧
      descriptor.application = application ∧ descriptor.binding.server_pin = before.1.1.server.pin ∧
      published.control = ⟨next⟩ ∧ published.key_id = next ∧
      BuildResponseFields cfg.setup.source root descriptor published.encoded after ∧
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
  obtain ⟨descriptor, published, middle, candidate, app, pin, publishedControl, publishedId, fields, member⟩ :=
    control_frontend_build_zero_response_supported initial prepared owned root direction stop next ready application one
      front roster samePin sameBinding pinKey allocated masked selected
      ((server_store_render cfg.setup.source root before masked (server_store_mask before)).trans found) vacant rooted
  refine ⟨descriptor, published, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinFrontendH
    { front with «control» := ⟨next⟩, sessions := [none] } middle,
    candidate, app, pin, publishedControl, publishedId,
    build_response_fields_store cfg.setup.source root descriptor published.encoded middle _ rfl fields,
    ?_, rfl, rfl, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run, simulateQ_map, support_map]
  exact ⟨((.ok (some (next, published.encoded)), { front with «control» := ⟨next⟩, sessions := [none] }), middle), member, rfl⟩


end Control
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BuildResponseFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BuildResponseFields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_response_fields_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_response_fields_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_occupancy_response_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_occupancy_response_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_complete_response_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_complete_response_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_build_zero_response_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_frontend_build_zero_response_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_h_response_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_h_response_supported

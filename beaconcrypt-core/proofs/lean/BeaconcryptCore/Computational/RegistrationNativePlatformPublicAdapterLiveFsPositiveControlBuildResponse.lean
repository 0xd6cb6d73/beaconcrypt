-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildRaw
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView
/-! The same actual completion carries its response view, parser readback and installed kernel together. Stateful sealing, publication and installation retain their actual intermediate and final states; no whole-SDK success theorem or source inverse is used. -/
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
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat} {Reader Response : Type}
local notation "sourceCoins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "controlSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac
local notation "keyView" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView
local notation "sourceAllocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "sourceErased" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased
local notation "sourceHelper" => RegistrationNativePlatformConcreteSource.helper
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
local notation "sourceWriter" => RegistrationNativePlatformConcreteSource.writer
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets

/-- Concrete completion retains one actual response view and its own kernel, binding, parser result and installed peer. -/
theorem control_source_complete_response (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (control : pqxdh.ServerState) (pending : registration.ServerRecordAead) (header : Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.pending.seal.context.plaintext = pending.state.application)
    (prefixed : pending.pending.seal.context.prefix = .Some header)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (matching : pending.state.binding.server_pin.public_key = credential.publicKey)
    (allocated : pqxdh.server_next_key_id control = .ok (.Ok pending.state.candidate.key_id))
    (nextId : pending.state.candidate.next_state.last_key_id = pending.state.candidate.key_id)
    (before : RegistrationServerRootCompiler.Local n) (selected : PqxdhRecordLiftWorld.Server)
    (found : before.world.1.server = some selected)
    (vacant : selected.records.server.peers pending.state.candidate.key_id = none) (previous : Unit)
    (result : (RustM (RegistrationWorldServerCompletion.Result (alloc.vec.Vec U8)) × RegistrationServerRootCompiler.Local n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
      (RegistrationNativePlatformSourceSeal.sealing sourceCoins controlSetup codec keyView () sourceAllocation)
      (RegistrationNativePlatformSourceSeal.hash sourceCoins controlSetup codec sourceErased)
      (RegistrationNativePlatformSourceBuild.write sourceHelper)
      (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential))
      (RegistrationNativePlatformServerCompletion.capability sourceCoins)
      (RegistrationNativePlatformSourceBuild.encode sourceWriter) control pending).run before).run previous)) :
    ∃ (completed : registration.ServerResponseHash)
      (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
      (view : registration.SignedResponseView) (current : PqxdhRecordLiftWorld.Server),
      result.1.1 = .ok (.Ok ⟨published.control, published.binding.assigned_key_id, published.encoded⟩) ∧
      completed.candidate = pending.state.candidate ∧ completed.binding = pending.state.binding ∧
      completed.kernel = pending.pending.seal.advanced ∧ completed.ciphertext.val.length = 89 ∧
      published.kernel = completed.kernel ∧
      published.binding = RegistrationPublication.completedBinding completed.binding completed.candidate.key_id ∧
      published.control = completed.candidate.next_state ∧
      RegistrationNativePlatformConcreteSource.wire.encodeResponse view = .Some (TranscriptAuthParts.absSlice published.encoded) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed view ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket view) ∧
      result.1.2.world.1.server = some current ∧
      current.records.server.peers published.binding.assigned_key_id = some
        ⟨(PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).identity, published.kernel,
          (PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).associatedArray selected.records.server.identity⟩ := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨record, called, continued⟩ := supported
  obtain ⟨completed, returned, candidate, binding, recordKernel, length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead.from_aead controlHmac codec pending header
      one context prefixed raw before previous record called
  have recordFrame : record.1.2.world.1.server = before.world.1.server :=
    source_aead_keeps controlSetup codec keyView () sourceAllocation sourceErased sourceHelper sourceCoins pending
      before previous record.1 record.2 called
  simp only [returned, RegistrationNativePlatformServerCompletion.continueResult,
    StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨publication, publishedSupport, installedSupport⟩ := continued
  obtain ⟨published, publishedReply, _kernel, _control⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.program completed
      ((congrArg (fun value => value.server_pin.public_key) binding).trans matching) (by omega)
      record.1.2 record.2 publication publishedSupport
  have publicationFrame : publication.1.2.world.1.server = record.1.2.world.1.server :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.publication sourceCoins
      (RegistrationNativeMldsa.owned source credential) sourceWriter completed
      record.1.2 record.2 publication.1 publication.2 publishedSupport
  have packedSupport : (.ok (.Ok published), (publication.1.2, publication.2)) ∈ support
      ((RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformServerPublication.program
        (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential))
        (RegistrationNativePlatformSourceBuild.encode sourceWriter) completed)).run (record.1.2, record.2)) := by
    simpa only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map] using
      (show (.ok (.Ok published), (publication.1.2, publication.2)) ∈
          (fun actual => (actual.1.1, (actual.1.2, actual.2))) '' support
            (((RegistrationNativePlatformServerPublication.program
              (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential))
              (RegistrationNativePlatformSourceBuild.encode sourceWriter) completed).run record.1.2).run record.2) from
        ⟨publication, publishedSupport, congrArg (fun value => (value, (publication.1.2, publication.2))) publishedReply⟩)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack] at packedSupport
  obtain ⟨keptKernel, fullBinding, fullControl⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains
      (fun query => RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential) query))
      (fun view => RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformSourceBuild.encode sourceWriter view))
      completed published (record.1.2, record.2) (publication.1.2, publication.2) packedSupport
  have actualId : published.binding.assigned_key_id = pending.state.candidate.key_id := by
    simp only [fullBinding, RegistrationPublication.completedBinding, candidate]
  obtain ⟨view, encoded, fields, decoded⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.source_program
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets
      (RegistrationNativePlatformServerCompletion.outgoing sourceCoins (RegistrationNativeMldsa.owned source credential))
      completed published record.1.2 publication.1.2 record.2 publication.2
      (by
        have same : ((.ok (.Ok published), publication.1.2), publication.2) = publication :=
          Prod.ext (Prod.ext publishedReply.symm rfl) rfl
        rw [same]
        exact publishedSupport)
  obtain ⟨after, inserted, _owners, _seeds, _used, current, currentFound, peer⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert.insert control published
      (by simpa only [fullControl, candidate, nextId] using allocated) publication.1.2 selected
      (publicationFrame.trans (recordFrame.trans found)) (by simpa only [actualId] using vacant)
  simp only [publishedReply, inserted, StateT.run_pure, mem_support_pure_iff] at installedSupport
  refine ⟨completed, published, view, current, congrArg (fun value => value.1.1) installedSupport,
    candidate, binding, recordKernel, length, keptKernel, fullBinding, fullControl,
    encoded, fields, decoded, ?_, peer⟩
  simpa only [installedSupport] using currentFound

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source

private theorem control_sealing_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    RegistrationNativePlatformSourceSeal.sealing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation =
    RegistrationNativePlatformSourceSeal.sealing (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation := by
  rfl

private theorem control_record_hash_eq {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (m := StateT Unit ProbComp) RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased =
    RegistrationNativePlatformSourceSeal.hash (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      (m := StateT Unit ProbComp) RegistrationNativePlatformMldsaProgram.coins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
      codec RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased := by
  rfl

/-- The same actual H suffix yields its exact encoded response and installed rendered kernel from one source support preimage. -/
theorem control_completion_response
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential)
    (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (header : Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.context.plaintext = pending.state.application)
    (prefixed : pending.context.prefix = .Some header) (raw : pending.context.encoding = .Raw)
    (matching : pending.state.binding.server_pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok pending.state.candidate.key_id))
    (nextId : pending.state.candidate.next_state.last_key_id = pending.state.candidate.key_id)
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers pending.state.candidate.key_id = none)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.view cfg.failure cfg.allocation)
        (recordHashH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.erased) (writeRecordH cfg.helper)
        (signingH cfg.credential) (encodeResponseH cfg.writer) installKernelH current pending).run before)) →
    ∃ (completed : registration.ServerResponseHash)
      (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
      (view : registration.SignedResponseView) (current : PqxdhRecordLiftWorld.Server),
      result.1 = .ok (.Ok ⟨published.control, published.binding.assigned_key_id, published.encoded⟩) ∧
      completed.candidate = pending.state.candidate ∧ completed.binding = pending.state.binding ∧
      completed.kernel = renderKernel cfg.setup.source root pending.kernel ∧ completed.ciphertext.val.length = 89 ∧
      published.kernel = completed.kernel ∧
      published.binding = RegistrationPublication.completedBinding completed.binding completed.candidate.key_id ∧
      published.control = completed.candidate.next_state ∧
      RegistrationNativePlatformConcreteSource.wire.encodeResponse view = .Some (TranscriptAuthParts.absSlice published.encoded) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed view ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket view) ∧
      (projW cfg.setup.source root result.2).1.1.1.server.world.world.1.server = some current ∧
      current.records.server.peers published.binding.assigned_key_id = some
        ⟨(PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).identity, published.kernel,
          (PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).associatedArray selected.records.server.identity⟩ := by
  dsimp only
  intro supported
  obtain ⟨actual, member, reply, localState, _platform⟩ :=
    (let cfg := controlRuntime initial prepared
     completion_local_support cfg.setup
       (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
       cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
       root world stop current pending before result supported)
  obtain ⟨completed, published, view, current, returned, candidate, binding, kernel, length, keptKernel, fullBinding, fullControl, encoded, fields, decoded, foundCurrent, peer⟩ :=
    (let cfg := controlRuntime initial prepared
     control_source_complete_response
       (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) current
       (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel cfg.setup.source root) pending)
       header one context prefixed raw (by simpa only [RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native, owned] using matching) allocated nextId
       (projW cfg.setup.source root before).1.1.1.server.world selected found vacant
       (projW cfg.setup.source root before).1.1.2 actual
       (by
         dsimp only [cfg, controlRuntime, RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration] at member
         convert member using 1
         rw [← control_sealing_eq, ← control_record_hash_eq]
         dsimp only [cfg, controlRuntime, RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.allocateJoin,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame,
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets]
         unfold RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.allocateJoin
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
           RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets
         rw [owned]))
  refine ⟨completed, published, view, current, reply.symm.trans returned,
    candidate, binding, kernel, length, keptKernel, fullBinding, fullControl,
    encoded, fields, decoded, ?_, peer⟩
  rw [← localState]
  exact foundCurrent

/-- The unchanged real schedule and suffix supply one same-response view and exact installed rendered kernel at the actual reached state. -/
theorem control_build_service_response
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (owned : initial.credential = credential)
    (root : PqxdhSecretInputKdf.RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (current : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (one : descriptor.application.val.length = 1)
    (matching : descriptor.binding.server_pin.public_key = initial.credential.publicKey)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok descriptor.candidate.key_id))
    (nextId : descriptor.candidate.next_state.last_key_id = descriptor.candidate.key_id)
    (before : StateH n control Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers descriptor.candidate.key_id = none)
    (rooted : before.1.1.roots reference = .root)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ (CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins)
      ((buildServiceH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer current reference descriptor).run before)) →
    ∃ (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
      (completed : registration.ServerResponseHash)
      (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
      (view : registration.SignedResponseView) (currentPeer : PqxdhRecordLiftWorld.Server),
      result.1 = .ok (.Ok ⟨published.control, published.binding.assigned_key_id, published.encoded⟩) ∧
      pending.state = ⟨descriptor.candidate, descriptor.binding, descriptor.application⟩ ∧
      pending.kernel.control.send_sequence = 1#u64 ∧ pending.kernel.control.receive_sequence = 0#u64 ∧
      pending.kernel.send_chain = (.serverToBeacon, .lineage 1) ∧
      pending.kernel.receive_chain = (.beaconToServer, .lineage 0) ∧
      completed.candidate = descriptor.candidate ∧ completed.binding = descriptor.binding ∧
      completed.ciphertext.val.length = 89 ∧
      published.kernel = renderKernel cfg.setup.source root pending.kernel ∧
      published.binding = RegistrationPublication.completedBinding descriptor.binding descriptor.candidate.key_id ∧
      published.control = descriptor.candidate.next_state ∧
      RegistrationNativePlatformConcreteSource.wire.encodeResponse view = .Some (TranscriptAuthParts.absSlice published.encoded) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed view ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket view) ∧
      (projW cfg.setup.source root result.2).1.1.1.server.world.world.1.server = some currentPeer ∧
      currentPeer.records.server.peers published.binding.assigned_key_id = some
        ⟨(PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).identity, published.kernel,
          (PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).associatedArray selected.records.server.identity⟩ := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  obtain ⟨pending, run, state, sending, receiving, sendChain, receiveChain, _material,
      plaintext, encoding, _sequence, header, prefixed⟩ :=
    build_service_control_world_run cfg direction stop current reference descriptor before rooted
  rw [run] at supported
  have foundAfter := (server_store_render cfg.setup.source root before (buildScheduleAfter before) rfl).trans found
  obtain ⟨completed, published, view, currentPeer, reply, candidate, binding, kernel, length,
      keptKernel, fullBinding, fullControl, encoded, fields, decoded, foundCurrent, peer⟩ :=
    control_completion_response initial prepared owned root (controlWorld direction) stop current pending header
      (by simpa only [state] using one)
      (by simpa only [state] using plaintext) prefixed encoding
      (by simpa only [state] using matching)
      (by simpa only [state] using allocated)
      (by simpa only [state] using nextId)
      (buildScheduleAfter before) selected foundAfter
      (by simpa only [state] using vacant) result supported
  exact ⟨pending, completed, published, view, currentPeer, reply, state,
    sending, receiving, sendChain, receiveChain,
    by simpa only [state] using candidate,
    by simpa only [state] using binding,
    length, keptKernel.trans kernel,
    by simpa only [candidate, binding, state] using fullBinding,
    by simpa only [candidate, state] using fullControl,
    encoded, fields, decoded, foundCurrent, peer⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_complete_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_complete_response

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_completion_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_completion_response

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_response

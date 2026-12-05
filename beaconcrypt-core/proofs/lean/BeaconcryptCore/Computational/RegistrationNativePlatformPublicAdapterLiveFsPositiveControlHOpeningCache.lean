-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildContext
/-! The exact first-record frame and CTX cache receipt belong to the response of the same successful source suffix and its actual H support preimage. Only the original seal/hash source fields are compared; full Runtime, KEM and reached states remain distinct. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame reservePackets erased)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat} {Reader Response : Type}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "view" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "write" => RegistrationNativePlatformSourceBuild.write helper
local notation "outgoing" => RegistrationNativePlatformServerCompletion.outgoing coins (RegistrationNativeMldsa.owned source credential)
local notation "encode" => RegistrationNativePlatformSourceBuild.encode writer

/-- The actual installed response and its first-record CTX receipt retain the same source publication witness and complete reached cache. -/
theorem control_source_cached_response (codec : PqxdhServerAuthExperiment.Codec Reader Response)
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
      (RegistrationNativePlatformSourceSeal.sealing coins (setup controlHmac) codec view () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup controlHmac) codec erased) write outgoing
      (RegistrationNativePlatformServerCompletion.capability coins) encode control pending).run before).run previous)) :
    ∃ (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest)
      (published : registration.PublishedServerResponse (alloc.vec.Vec U8)) (packet : registration.SignedResponseView),
      result.1.1 = .ok (.Ok ⟨published.control, published.binding.assigned_key_id, published.encoded⟩) ∧
      completed.candidate = pending.state.candidate ∧ completed.binding = pending.state.binding ∧
      completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val = header.val ++ pending.state.application.val ++
        (Array.repeat 16#usize 0#u8).val ++ (RegistrationAuthenticationShared.digestArray digest).val ∧
      result.1.2.world.1.primitive.2 ((), Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes pending.pending.seal.material.key.bytes,
          PqxdhRefinement.absBytes pending.pending.seal.material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes pending.pending.seal.context.associated_data,
          pending.pending.seal.sequence.val, pending.pending.seal.context.sender_kid.val⟩
        (PqxdhRefinement.absBytes (Array.repeat 16#usize 0#u8))) = some digest ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed packet ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket packet) := by
  obtain ⟨completed, digest, published, packet, candidate, binding, kernel, frame, cached,
      _encoded, fields, decoded, recorded, publication, recordSupport, recordReply,
      publishedSupport, publishedReply, installedSupport⟩ :=
    control_source_completion_cached_frame controlHmac codec control pending header one context prefixed raw matching
      before previous result supported
  have recordFrame : recorded.1.2.world.1.server = before.world.1.server :=
    source_aead_keeps (setup controlHmac) codec view () allocation erased helper coins pending
      before previous recorded.1 recorded.2 recordSupport
  have publicationFrame : publication.1.2.world.1.server = recorded.1.2.world.1.server :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.publication coins
      (RegistrationNativeMldsa.owned source credential) writer completed
      recorded.1.2 recorded.2 publication.1 publication.2 publishedSupport
  have packedSupport : (.ok (.Ok published), (publication.1.2, publication.2)) ∈ support
      ((RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformServerPublication.program
        outgoing encode completed)).run (recorded.1.2, recorded.2)) := by
    simpa only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map] using
      (show (.ok (.Ok published), (publication.1.2, publication.2)) ∈
          (fun actual => (actual.1.1, (actual.1.2, actual.2))) '' support
            (((RegistrationNativePlatformServerPublication.program outgoing encode completed).run recorded.1.2).run recorded.2) from
        ⟨publication, publishedSupport, congrArg (fun value => (value, (publication.1.2, publication.2))) publishedReply⟩)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack] at packedSupport
  obtain ⟨_keptKernel, fullBinding, fullControl⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains
      (fun query => RegistrationNativePlatformPackedState.pack (outgoing query))
      (fun value => RegistrationNativePlatformPackedState.pack (encode value))
      completed published (recorded.1.2, recorded.2) (publication.1.2, publication.2) packedSupport
  have actualId : published.binding.assigned_key_id = pending.state.candidate.key_id := by
    simp only [fullBinding, RegistrationPublication.completedBinding, candidate]
  obtain ⟨_after, inserted, _owners, _seeds, _used, _current, _currentFound, _peer⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert.insert control published
      (by simpa only [fullControl, candidate, nextId] using allocated) publication.1.2 selected
      (publicationFrame.trans (recordFrame.trans found)) (by simpa only [actualId] using vacant)
  rw [inserted] at installedSupport
  simp only [StateT.run_pure, mem_support_pure_iff] at installedSupport
  exact ⟨completed, digest, published, packet, congrArg (fun value => value.1.1) installedSupport,
    candidate, binding, kernel, frame, cached, fields, decoded⟩

private theorem cache_control_sealing_eq {Reader Response : Type}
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

private theorem cache_control_record_hash_eq {Reader Response : Type}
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


/-- Actual H completion transports its own response and retained CTX receipt from the same full source execution. -/
theorem control_completion_cached_response
    (initial : RegistrationNativeExperiment.Initial n Unit source)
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
    (before : StateH n source Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers pending.state.candidate.key_id = none)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.view cfg.failure cfg.allocation)
        (recordHashH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) cfg.erased) (writeRecordH cfg.helper)
        (signingH cfg.credential) (encodeResponseH cfg.writer) installKernelH current pending).run before)) →
    ∃ (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest)
      (published : registration.PublishedServerResponse (alloc.vec.Vec U8)) (packet : registration.SignedResponseView),
      result.1 = .ok (.Ok ⟨published.control, published.binding.assigned_key_id, published.encoded⟩) ∧
      completed.candidate = pending.state.candidate ∧ completed.binding = pending.state.binding ∧
      completed.kernel = renderKernel cfg.setup.source root pending.kernel ∧
      completed.ciphertext.val = header.val ++ pending.state.application.val ++
        (Array.repeat 16#usize 0#u8).val ++ (RegistrationAuthenticationShared.digestArray digest).val ∧
      sharedCacheH result.2 ((), Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes pending.material.key.bytes, PqxdhRefinement.absBytes pending.material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes pending.context.associated_data, pending.sequence.val, pending.context.sender_kid.val⟩
        (PqxdhRefinement.absBytes (Array.repeat 16#usize 0#u8))) = some digest ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed packet ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket packet) := by
  dsimp only
  intro supported
  obtain ⟨actual, member, reply, localState, _platform⟩ :=
    (let cfg := controlRuntime initial prepared
     completion_local_support cfg.setup
       (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
       cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
       root world stop current pending before result supported)
  obtain ⟨completed, digest, published, packet, returned, candidate, binding, kernel, frame, cached, fields, decoded⟩ :=
    (let cfg := controlRuntime initial prepared
     control_source_cached_response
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
         rw [← cache_control_sealing_eq, ← cache_control_record_hash_eq]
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
  refine ⟨completed, digest, published, packet, reply.symm.trans returned,
    candidate, binding, kernel, frame, ?_, fields, decoded⟩
  rw [localState] at cached
  exact cached

/-- The original two-KDF service retains its same pending, response frame and shared-cache receipt at the actual reached H state. -/
theorem control_build_service_cached_response
    (initial : RegistrationNativeExperiment.Initial n Unit source)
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
    (before : StateH n source Unit Unit) (selected : PqxdhRecordLiftWorld.Server)
    (found : (projW (controlRuntime initial prepared).setup.source root before).1.1.1.server.world.world.1.server = some selected)
    (vacant : selected.records.server.peers descriptor.candidate.key_id = none)
    (rooted : before.1.1.roots reference = .root)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source Unit Unit) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ (CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins)
      ((buildServiceH cfg.setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer current reference descriptor).run before)) →
    ∃ (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
      (header : Array U8 8#usize) (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest)
      (published : registration.PublishedServerResponse (alloc.vec.Vec U8)) (packet : registration.SignedResponseView),
      result.1 = .ok (.Ok ⟨published.control, published.binding.assigned_key_id, published.encoded⟩) ∧
      pending.state = ⟨descriptor.candidate, descriptor.binding, descriptor.application⟩ ∧
      pending.material = RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (controlCell 1)) ∧
      pending.sequence.val = 1 ∧ pending.context.plaintext = descriptor.application ∧
      pending.context.encoding = .Raw ∧ pending.context.prefix = .Some header ∧
      pending.context.associated_data = descriptor.binding.associated_data ∧
      pending.context.sender_kid = descriptor.candidate.server_identity_key_id ∧
      PqxdhRefinement.absBytes header = Pqxdh.LE64 descriptor.candidate.key_id.val ∧
      completed.candidate = descriptor.candidate ∧ completed.binding = descriptor.binding ∧
      completed.ciphertext.val = header.val ++ descriptor.application.val ++
        (Array.repeat 16#usize 0#u8).val ++ (RegistrationAuthenticationShared.digestArray digest).val ∧
      sharedCacheH result.2 ((), Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes pending.material.key.bytes, PqxdhRefinement.absBytes pending.material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes pending.context.associated_data, pending.sequence.val, pending.context.sender_kid.val⟩
        (PqxdhRefinement.absBytes (Array.repeat 16#usize 0#u8))) = some digest ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed packet ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket packet) := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  obtain ⟨pending, run, state, _sending, _receiving, _sendChain, _receiveChain, material,
      plaintext, encoding, sequence, associated, sender, header, prefixed, headerBytes⟩ :=
    build_service_control_context_run cfg direction stop current reference descriptor before rooted
  rw [run] at supported
  have foundAfter := (server_store_render cfg.setup.source root before (buildScheduleAfter before) rfl).trans found
  obtain ⟨completed, digest, published, packet, reply, candidate, binding, _kernel, frame, cached, fields, decoded⟩ :=
    control_completion_cached_response initial prepared owned root (controlWorld direction) stop current pending header
      (by simpa only [state] using one) (by simpa only [state] using plaintext) prefixed encoding
      (by simpa only [state] using matching) (by simpa only [state] using allocated)
      (by simpa only [state] using nextId) (buildScheduleAfter before) selected foundAfter
      (by simpa only [state] using vacant) result supported
  exact ⟨pending, header, completed, digest, published, packet, reply, state, material, sequence,
    plaintext, encoding, prefixed, associated, sender, headerBytes, by simpa only [state] using candidate,
    by simpa only [state] using binding, by simpa only [state] using frame, cached, fields, decoded⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_cached_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_cached_response

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_completion_cached_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_completion_cached_response

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_cached_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_build_service_cached_response

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningCommitment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceFrames
/-! The actual first-record commitment receipt survives its real raw writer, response publication and Server installation. The retained digest belongs to the same full source execution and transcript; no cache or successful callback certificate is supplied at the initialized endpoint. -/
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
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat} {Reader Response : Type}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "view" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView
local notation "write" => RegistrationNativePlatformSourceBuild.write (RegistrationNativePlatformConcreteSource.helper reserveFrame)
local notation "outgoing" => RegistrationNativePlatformServerCompletion.outgoing coins (RegistrationNativeMldsa.owned source credential)
local notation "encode" => RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets)

/-- The actual commitment query and subsequent raw write retain their own digest in the same final source cache and frame. -/
theorem control_record_commitment_cached_frame (hmac : PqxdhSecretInputKdf.HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerRecordCommitment)
    (one : pending.state.application.val.length = 1) (nine : pending.pending.ciphertext.val.length = 9)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (before : RegistrationServerRootCompiler.Local n) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × RegistrationServerRootCompiler.Local n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCommitment.fromCommitment
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest),
      result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val = pending.pending.ciphertext.val ++ pending.pending.tag.val ++
        (RegistrationAuthenticationShared.digestArray digest).val ∧
      result.1.2.world.1.primitive.2 ((), PqxdhRefinement.absBytes pending.pending.transcript.bytes) = some digest := by
  rw [RegistrationNativePlatformCommitment.fromCommitment_run] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨hashed, called, continued⟩ := supported
  obtain ⟨oldDigest, returned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.source_hash
    hmac codec erased pending.pending.transcript before previous hashed called
  have sameHashed : ((.ok (.Some (RegistrationAuthenticationShared.digestArray oldDigest), erased), hashed.1.2), hashed.2) = hashed :=
    Prod.ext (Prod.ext returned.symm rfl) rfl
  obtain ⟨_replacement, _native, digest, digestReply, _growth, cached⟩ :=
    RegistrationNativePlatformHashReceipt.source coins (setup hmac) codec erased pending.pending.transcript
      (.Some (RegistrationAuthenticationShared.digestArray oldDigest)) erased before hashed.1.2 previous hashed.2
      (by rw [sameHashed]; exact called)
  have sameArray : RegistrationAuthenticationShared.digestArray oldDigest = RegistrationAuthenticationShared.digestArray digest := by
    simpa only [core.option.Option.Some, Option.some.injEq] using digestReply
  rw [returned] at continued
  obtain ⟨next, resumed, state, sealSame, body, tag, commitment⟩ :=
    RegistrationRecords.server_commitment_reply_refines pending (RegistrationAuthenticationShared.digestArray oldDigest)
  simp only [bind_tc_ok, resumed, RegistrationNativePlatformServerRecord.continueResult] at continued
  obtain ⟨completed, candidate, binding, kernel, ciphertext, ended⟩ := control_record_write_frame next
    (by simpa only [state] using one) (by simpa only [body] using nine)
    (by simpa only [sealSame] using raw) hashed.1.2
  rw [ended] at continued
  simp only [StateT.run_pure, mem_support_pure_iff] at continued
  refine ⟨completed, digest, congrArg (fun value => value.1.1) continued, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [state] using candidate
  · simpa only [state] using binding
  · simpa only [sealSame] using kernel
  · rw [ciphertext]
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.encoded, body, tag, commitment, sameArray]
  · simpa only [continued] using cached

attribute [local irreducible] RegistrationNativePlatformCommitment.fromCommitment registration.ServerRecordAead.resume

/-- The real prefixed AEAD, commitment and raw writer keep the exact CTX digest at their reached record cache. -/
theorem control_record_aead_cached_frame (hmac : PqxdhSecretInputKdf.HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerRecordAead) (header : Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.pending.seal.context.plaintext = pending.state.application)
    (prefixed : pending.pending.seal.context.prefix = .Some header)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (before : RegistrationServerRootCompiler.Local n) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × RegistrationServerRootCompiler.Local n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec view () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest),
      result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val = header.val ++ pending.state.application.val ++
        (Array.repeat 16#usize 0#u8).val ++ (RegistrationAuthenticationShared.digestArray digest).val ∧
      result.1.2.world.1.primitive.2 ((), Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes pending.pending.seal.material.key.bytes,
          PqxdhRefinement.absBytes pending.pending.seal.material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes pending.pending.seal.context.associated_data,
          pending.pending.seal.sequence.val, pending.pending.seal.context.sender_kid.val⟩
        (PqxdhRefinement.absBytes (Array.repeat 16#usize 0#u8))) = some digest := by
  have request : pending.request = .ok ⟨pending.pending.seal.material.key.bytes,
      pending.pending.seal.material.nonce.bytes, pending.pending.seal.context.associated_data,
      .Prefixed header pending.state.application⟩ := by
    simp only [registration.ServerRecordAead.request, record_effects.SealAead.request,
      ratchet.concrete.SendSeal.impl.material, ratchet.concrete.SendSeal.impl.context,
      ratchet.RatchetMaterial.impl.key, ratchet.RatchetMaterial.impl.nonce,
      ratchet.RatchetKey.as_bytes, ratchet.RatchetNonce.as_bytes,
      record_effects.SealFrameContext.plaintext_request, bind_tc_ok, context, prefixed]
  simp only [RegistrationNativePlatformSourceRecord.fromAeadWithHash, request,
    RegistrationNativePlatformServerRecord.continueWith] at supported
  obtain ⟨sealed, called, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
  have returned := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.source_prefixed hmac codec
    pending.pending.seal.material.key.bytes pending.pending.seal.material.nonce.bytes
    pending.pending.seal.context.associated_data header pending.state.application one before previous sealed called
  change result ∈ support (((RegistrationNativePlatformServerRecord.continueResult
    (do let reply ← sealed.1.1; pending.resume reply)
    (RegistrationNativePlatformCommitment.fromCommitment
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write)).run sealed.1.2).run sealed.2) at continued
  rw [returned] at continued
  obtain ⟨next, resumed, state, sealSame, body, tag, transcript⟩ :=
    RegistrationRecords.server_aead_reply_refines pending
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined header pending.state.application one)
      (Array.repeat 16#usize 0#u8)
  change result ∈ support (((RegistrationNativePlatformServerRecord.continueResult
    (pending.resume (.Some (RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined
      header pending.state.application one, Array.repeat 16#usize 0#u8)))
    (RegistrationNativePlatformCommitment.fromCommitment
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write)).run sealed.1.2).run sealed.2) at continued
  rw [resumed] at continued
  change result ∈ support (((RegistrationNativePlatformCommitment.fromCommitment
    (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write next).run sealed.1.2).run sealed.2) at continued
  obtain ⟨completed, digest, reply, candidate, binding, kernel, frame, cached⟩ :=
    control_record_commitment_cached_frame hmac codec next (by simpa only [state] using one)
      (by rw [body]; simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined,
        List.length_append, header.property, one]; rfl)
      (by simpa only [sealSame] using raw) sealed.1.2 sealed.2 result continued
  refine ⟨completed, digest, reply, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [state] using candidate
  · simpa only [state] using binding
  · simpa only [sealSame] using kernel
  · simpa only [body, tag, RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined] using frame
  · rw [transcript] at cached
    exact cached

attribute [local irreducible] RegistrationNativePlatformSourceRecord.fromAeadWithHash
  RegistrationNativePlatformServerPublication.program RegistrationNativePlatformServerCompletion.installWith

/-- The same complete source suffix retains its exact first-record CTX receipt after real response publication and installation. -/
theorem control_source_completion_cached_frame (hmac : PqxdhSecretInputKdf.HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (control : pqxdh.ServerState) (pending : registration.ServerRecordAead) (header : Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.pending.seal.context.plaintext = pending.state.application)
    (prefixed : pending.pending.seal.context.prefix = .Some header)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (matching : pending.state.binding.server_pin.public_key = credential.publicKey)
    (before : RegistrationServerRootCompiler.Local n) (previous : Unit)
    (result : (RustM (RegistrationWorldServerCompletion.Result (alloc.vec.Vec U8)) × RegistrationServerRootCompiler.Local n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
      (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec view () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write outgoing
      (RegistrationNativePlatformServerCompletion.capability coins) encode control pending).run before).run previous)) :
    ∃ (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest)
      (published : registration.PublishedServerResponse (alloc.vec.Vec U8)) (packet : registration.SignedResponseView),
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
      RegistrationNativePlatformConcreteSource.wire.encodeResponse packet = .Some (TranscriptAuthParts.absSlice published.encoded) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed packet ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket packet) ∧
      ∃ recorded publication,
        recorded ∈ support (((RegistrationNativePlatformSourceRecord.fromAeadWithHash
          (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec view () allocation)
          (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous) ∧
        recorded.1.1 = .ok (.Ok completed) ∧
        publication ∈ support (((RegistrationNativePlatformServerPublication.program outgoing encode completed).run
          recorded.1.2).run recorded.2) ∧ publication.1.1 = .ok (.Ok published) ∧
        result ∈ support (((RegistrationNativePlatformServerCompletion.installWith
          (RegistrationNativePlatformServerCompletion.capability coins) control published).run publication.1.2).run publication.2) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete] at supported
  obtain ⟨recorded, recordSupport, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
  obtain ⟨completed, digest, recordReply, candidate, binding, kernel, frame, cached⟩ :=
    control_record_aead_cached_frame hmac codec pending header one context prefixed raw before previous recorded recordSupport
  change result ∈ support (((RegistrationNativePlatformServerCompletion.continueResult recorded.1.1
    (RegistrationNativePlatformSourceBuildCut.afterRecord coins (RegistrationNativeMldsa.owned source credential)
      (RegistrationNativePlatformConcreteSource.writer reservePackets) control)).run recorded.1.2).run recorded.2) at continued
  rw [recordReply] at continued
  change result ∈ support (((RegistrationNativePlatformSourceBuildCut.afterRecord coins
    (RegistrationNativeMldsa.owned source credential) (RegistrationNativePlatformConcreteSource.writer reservePackets)
    control completed).run recorded.1.2).run recorded.2) at continued
  have growth := RegistrationNativePlatformSourceFrames.afterRecord_cache coins
    (RegistrationNativeMldsa.owned source credential) (RegistrationNativePlatformConcreteSource.writer reservePackets)
    control completed recorded.1.2 recorded.2 result.1 result.2 continued
  have retained := growth cached
  change result ∈ support (((do
    let published ← RegistrationNativePlatformServerPublication.program outgoing encode completed
    RegistrationNativePlatformServerCompletion.continueResult published
      (RegistrationNativePlatformServerCompletion.installWith
        (RegistrationNativePlatformServerCompletion.capability coins) control)).run recorded.1.2).run recorded.2) at continued
  obtain ⟨publication, publishedSupport, installedSupport⟩ := OracleComp.mem_support_bind_peel _ _ continued
  have small : completed.ciphertext.val.length ≤ 100 := by
    rw [frame]
    simp only [List.length_append, header.property, one, (Array.repeat 16#usize 0#u8).property,
      (RegistrationAuthenticationShared.digestArray digest).property]
    decide
  obtain ⟨published, publishedReply, _publishedKernel, _publishedControl⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.program completed
      (by rw [binding]; exact matching) small recorded.1.2 recorded.2 publication publishedSupport
  have samePublication : ((.ok (.Ok published), publication.1.2), publication.2) = publication :=
    Prod.ext (Prod.ext publishedReply.symm rfl) rfl
  obtain ⟨packet, encoded, fields, decoded⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.source_program reservePackets
      outgoing completed published recorded.1.2 publication.1.2 recorded.2 publication.2
      (by rw [samePublication]; exact publishedSupport)
  change result ∈ support (((RegistrationNativePlatformServerCompletion.continueResult publication.1.1
    (RegistrationNativePlatformServerCompletion.installWith
      (RegistrationNativePlatformServerCompletion.capability coins) control)).run publication.1.2).run publication.2) at installedSupport
  rw [publishedReply] at installedSupport
  exact ⟨completed, digest, published, packet, candidate, binding, kernel, frame, retained,
    encoded, fields, decoded, recorded, publication, recordSupport, recordReply, publishedSupport,
    publishedReply, installedSupport⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_commitment_cached_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_commitment_cached_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_aead_cached_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_aead_cached_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_completion_cached_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_completion_cached_frame

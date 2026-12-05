-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningFrame
/-! The original complete source suffix retains one joint record, mutable hash, response publication and installation path. Its parser view refers to the same recorded body/tag/digest and genuine reached callback states, without an inverse from a native success theorem. -/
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
attribute [local irreducible] RegistrationNativePlatformSourceRecord.fromAeadWithHash
  RegistrationNativePlatformServerPublication.program RegistrationNativePlatformServerCompletion.installWith
variable {n : Nat} {Reader Response : Type}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "view" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView
local notation "write" => RegistrationNativePlatformSourceBuild.write (RegistrationNativePlatformConcreteSource.helper reserveFrame)
local notation "outgoing" => RegistrationNativePlatformServerCompletion.outgoing coins (RegistrationNativeMldsa.owned source credential)
local notation "encode" => RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets)

/-- The same published response field parses the real body/tag/digest frame with its original metadata, rather than relying only on a length or an unrelated source record. -/
theorem published_initial_frame_context (completed : registration.ServerResponseHash)
    (packet : registration.SignedResponseView) (header : Array U8 8#usize) (application : Slice U8)
    (one : application.val.length = 1) (digest : CtxRomAuth.CtxDigest)
    (frame : completed.ciphertext.val = header.val ++ application.val ++
      (Array.repeat 16#usize 0#u8).val ++ (RegistrationAuthenticationShared.digestArray digest).val)
    (fields : RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed packet)
    (associated : Array U8 151#usize) (sender : U64) :
    ∃ opened, record.OpenFrameContext.from_frame packet.application_ciphertext associated sender = .ok (.Some opened) ∧
      NativeRecordWrapper.PayloadView packet.application_ciphertext associated sender opened ∧
      opened.base_ciphertext.val = header.val ++ application.val ++ (Array.repeat 16#usize 0#u8).val ∧
      opened.tag.val = (Array.repeat 16#usize 0#u8).val ∧
      opened.commitment.val = (RegistrationAuthenticationShared.digestArray digest).val := by
  let plaintext := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined header application one
  have nine : plaintext.val.length = 9 := by
    simp only [plaintext, RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined,
      List.length_append, header.property, one]
    rfl
  have samePayload : packet.application_ciphertext =
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.encoded plaintext nine
        (Array.repeat 16#usize 0#u8) (RegistrationAuthenticationShared.digestArray digest) := by
    apply Subtype.ext
    exact (congrArg (fun value : Slice U8 => value.val) fields.2.2.2.2).trans frame
  obtain ⟨opened, parsed, views, base, tag, commitment⟩ := encoded_initial_frame_context plaintext nine
    (Array.repeat 16#usize 0#u8) (RegistrationAuthenticationShared.digestArray digest) associated sender
  rw [← samePayload] at parsed views
  refine ⟨opened, parsed, views, ?_, tag, commitment⟩
  exact base

/-- Actual complete source support retains the same successfully recorded frame, its real hash/cache cut, response view and original installation continuation with all full states. -/
theorem control_source_completion_frame (hmac : PqxdhSecretInputKdf.HmacSha512)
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
    ∃ (completed : registration.ServerResponseHash) (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
      (packet : registration.SignedResponseView) (digest : CtxRomAuth.CtxDigest)
      (next : registration.ServerRecordCommitment), ∃ recorded sealed hashed publication,
      recorded ∈ support (((RegistrationNativePlatformSourceRecord.fromAeadWithHash
        (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec view () allocation)
        (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous) ∧
      recorded.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val = header.val ++ pending.state.application.val ++
        (Array.repeat 16#usize 0#u8).val ++ (RegistrationAuthenticationShared.digestArray digest).val ∧
      sealed ∈ support (((RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec view () allocation
        ⟨pending.pending.seal.material.key.bytes, pending.pending.seal.material.nonce.bytes,
          pending.pending.seal.context.associated_data, .Prefixed header pending.state.application⟩).run before).run previous) ∧
      next.state = pending.state ∧ next.pending.seal = pending.pending.seal ∧
      PqxdhRefinement.absBytes next.pending.transcript.bytes = Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes pending.pending.seal.material.key.bytes,
          PqxdhRefinement.absBytes pending.pending.seal.material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes pending.pending.seal.context.associated_data,
          pending.pending.seal.sequence.val, pending.pending.seal.context.sender_kid.val⟩
        (PqxdhRefinement.absBytes (Array.repeat 16#usize 0#u8)) ∧
      hashed ∈ support (((RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased
        next.pending.transcript).run sealed.1.2).run sealed.2) ∧
      hashed.1.2.world.1.primitive.2 ((), PqxdhRefinement.absBytes next.pending.transcript.bytes) = some digest ∧
      publication ∈ support (((RegistrationNativePlatformServerPublication.program outgoing encode completed).run
        recorded.1.2).run recorded.2) ∧ publication.1.1 = .ok (.Ok published) ∧
      RegistrationNativePlatformConcreteSource.wire.encodeResponse packet = .Some (TranscriptAuthParts.absSlice published.encoded) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields completed packet ∧
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket packet) ∧
      result ∈ support (((RegistrationNativePlatformServerCompletion.installWith
        (RegistrationNativePlatformServerCompletion.capability coins) control published).run publication.1.2).run publication.2) ∧
      ∃ opened, record.OpenFrameContext.from_frame packet.application_ciphertext
        pending.state.binding.associated_data pending.state.candidate.server_identity_key_id = .ok (.Some opened) ∧
        NativeRecordWrapper.PayloadView packet.application_ciphertext pending.state.binding.associated_data
          pending.state.candidate.server_identity_key_id opened ∧
        opened.base_ciphertext.val = header.val ++ pending.state.application.val ++ (Array.repeat 16#usize 0#u8).val ∧
        opened.tag.val = (Array.repeat 16#usize 0#u8).val ∧
        opened.commitment.val = (RegistrationAuthenticationShared.digestArray digest).val := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete] at supported
  obtain ⟨recorded, recordSupport, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
  obtain ⟨completed, oldDigest, next, sealed, hashed, sealSupport, state, sealSame, transcript,
      hashSupport, hashReturned, recordReply, candidate, binding, kernel, frame⟩ :=
    control_record_aead_frame hmac codec pending header one context prefixed raw before previous recorded recordSupport
  have sameHashed : ((.ok (.Some (RegistrationAuthenticationShared.digestArray oldDigest), erased), hashed.1.2), hashed.2) = hashed :=
    Prod.ext (Prod.ext hashReturned.symm rfl) rfl
  obtain ⟨_replacement, _native, digest, digestReply, _growth, cached⟩ :=
    RegistrationNativePlatformHashReceipt.source coins (setup hmac) codec erased next.pending.transcript
      (.Some (RegistrationAuthenticationShared.digestArray oldDigest)) erased sealed.1.2 hashed.1.2 sealed.2 hashed.2
      (by rw [sameHashed]; exact hashSupport)
  have sameArray : RegistrationAuthenticationShared.digestArray oldDigest = RegistrationAuthenticationShared.digestArray digest := by
    simpa only [core.option.Option.Some, Option.some.injEq] using digestReply
  rw [sameArray] at frame
  change result ∈ support (((RegistrationNativePlatformServerCompletion.continueResult recorded.1.1
    (fun response => do
      let published ← RegistrationNativePlatformServerPublication.program outgoing encode response
      RegistrationNativePlatformServerCompletion.continueResult published
        (RegistrationNativePlatformServerCompletion.installWith
          (RegistrationNativePlatformServerCompletion.capability coins) control))).run recorded.1.2).run recorded.2) at continued
  rw [recordReply] at continued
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
  exact ⟨completed, published, packet, digest, next, recorded, sealed, hashed, publication,
    recordSupport, recordReply, candidate, binding, kernel, frame, sealSupport, state, sealSame,
    transcript, hashSupport, cached, publishedSupport, publishedReply, encoded, fields, decoded, installedSupport,
    published_initial_frame_context completed packet header pending.state.application one digest frame fields
      pending.state.binding.associated_data pending.state.candidate.server_identity_key_id⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.published_initial_frame_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.published_initial_frame_context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_completion_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_source_completion_frame

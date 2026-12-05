-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningRun
/-! Actual first-record bytes retain their strict parser admission, borrowed slices and source writer continuation. The same callback support supplies its digest and full reached state; no successful opening or replacement record is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- Every actual admitted-size payload has the original complete parser result and exact borrowed slices, associated data and sender. -/
theorem initial_frame_context (payload : Slice U8) (associated : Array U8 151#usize) (sender : U64)
    (large : 80 < payload.val.length) :
    ∃ context, record.OpenFrameContext.from_frame payload associated sender = .ok (.Some context) ∧
      NativeRecordWrapper.PayloadView payload associated sender context := by
  obtain ⟨actual, parsed, fields⟩ := NativeRecordWrapper.payload_views payload associated sender
  cases actual with
  | none => omega
  | some context => exact ⟨context, parsed, fields.2⟩

section Source
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame erased)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter (encoded encoded_length)
variable {n : Nat} {Reader Response : Type}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "write" => RegistrationNativePlatformSourceBuild.write (RegistrationNativePlatformConcreteSource.helper reserveFrame)

/-- The real source write continuation returns exactly its own body, tag and digest in order and keeps its actual entered write marker. -/
theorem control_record_write_frame (pending : registration.ServerRecordWrite)
    (one : pending.state.application.val.length = 1)
    (nine : pending.pending.ciphertext.val.length = 9)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (before : RegistrationServerRootCompiler.Local n) :
    ∃ completed,
      completed.candidate = pending.state.candidate ∧ completed.binding = pending.state.binding ∧
      completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext = encoded pending.pending.ciphertext nine pending.pending.tag pending.pending.commitment ∧
      (RegistrationNativePlatformServerRecord.fromWrite write pending).run before =
        pure (.ok (.Ok completed), {before with recordRequests := before.recordRequests ++ [.write]}) := by
  have request : pending.request = .ok (.Raw (Array.make 3#usize
      [pending.pending.ciphertext, pending.pending.tag.to_slice, pending.pending.commitment.to_slice])) := by
    simp only [registration.ServerRecordWrite.request, record_effects.SealWrite.request,
      core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
      ratchet.concrete.SendSeal.impl.context, bind_tc_ok, raw]
  obtain ⟨completed, resumed, candidate, binding, kernel, ciphertext⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.resume pending one
      (encoded pending.pending.ciphertext nine pending.pending.tag pending.pending.commitment)
      (encoded_length _ _ _ _)
  refine ⟨completed, candidate, binding, kernel, ciphertext, ?_⟩
  simp only [RegistrationNativePlatformServerRecord.fromWrite, request,
    RegistrationNativePlatformServerRecord.continueWith, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.write_raw _ nine,
    pure_bind, StateT.run_pure, bind_tc_ok, resumed]

/-- The same supported mutable commitment/hash/raw-write run retains its actual hash witness and exact published frame bytes; no hash value or callback success is supplied by a caller. -/
theorem control_record_commitment_frame (hmac : PqxdhSecretInputKdf.HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerRecordCommitment)
    (one : pending.state.application.val.length = 1) (nine : pending.pending.ciphertext.val.length = 9)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (before : RegistrationServerRootCompiler.Local n) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × RegistrationServerRootCompiler.Local n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCommitment.fromCommitment
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest), ∃ hashed,
      hashed ∈ support (((RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased
        pending.pending.transcript).run before).run previous) ∧
      hashed.1.1 = .ok (.Some (RegistrationAuthenticationShared.digestArray digest), erased) ∧
      result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val = pending.pending.ciphertext.val ++ pending.pending.tag.val ++
        (RegistrationAuthenticationShared.digestArray digest).val := by
  rw [RegistrationNativePlatformCommitment.fromCommitment_run] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨hashed, called, continued⟩ := supported
  obtain ⟨digest, returned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.source_hash
    hmac codec erased pending.pending.transcript before previous hashed called
  rw [returned] at continued
  obtain ⟨next, resumed, state, sealSame, body, tag, commitment⟩ :=
    RegistrationRecords.server_commitment_reply_refines pending (RegistrationAuthenticationShared.digestArray digest)
  simp only [bind_tc_ok, resumed, RegistrationNativePlatformServerRecord.continueResult] at continued
  obtain ⟨completed, candidate, binding, kernel, ciphertext, ended⟩ := control_record_write_frame next
    (by simpa only [state] using one) (by simpa only [body] using nine)
    (by simpa only [sealSame] using raw) hashed.1.2
  rw [ended] at continued
  simp only [StateT.run_pure, mem_support_pure_iff] at continued
  refine ⟨completed, digest, hashed, called, returned, congrArg (fun value => value.1.1) continued,
    ?_, ?_, ?_, ?_⟩
  · simpa only [state] using candidate
  · simpa only [state] using binding
  · simpa only [sealSame] using kernel
  · rw [ciphertext]
    simp only [encoded, body, tag, commitment]

attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

attribute [local irreducible] RegistrationNativePlatformCommitment.fromCommitment registration.ServerRecordAead.resume

/-- The same actual prefixed AEAD/hash/write support exposes its own complete frame, retained selected material, original CTX preimage and actual hash state witness. -/
theorem control_record_aead_frame (hmac : PqxdhSecretInputKdf.HmacSha512)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerRecordAead) (header : Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.pending.seal.context.plaintext = pending.state.application)
    (prefixed : pending.pending.seal.context.prefix = .Some header)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (before : RegistrationServerRootCompiler.Local n) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × RegistrationServerRootCompiler.Local n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ (completed : registration.ServerResponseHash) (digest : CtxRomAuth.CtxDigest)
      (next : registration.ServerRecordCommitment), ∃ sealed hashed,
      sealed ∈ support (((RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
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
      hashed.1.1 = .ok (.Some (RegistrationAuthenticationShared.digestArray digest), erased) ∧
      result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val = header.val ++ pending.state.application.val ++
        (Array.repeat 16#usize 0#u8).val ++ (RegistrationAuthenticationShared.digestArray digest).val := by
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
  obtain ⟨completed, digest, hashed, hashSupport, hashReturned, reply, candidate, binding, kernel, frame⟩ :=
    control_record_commitment_frame hmac codec next (by simpa only [state] using one)
      (by rw [body]; simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined,
        List.length_append, header.property, one]; rfl)
      (by simpa only [sealSame] using raw) sealed.1.2 sealed.2 result continued
  refine ⟨completed, digest, next, sealed, hashed, called, state, sealSame, transcript, hashSupport,
    hashReturned, reply, ?_, ?_, ?_, ?_⟩
  · simpa only [state] using candidate
  · simpa only [state] using binding
  · simpa only [sealSame] using kernel
  · simpa only [body, tag, RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined] using frame

/-- Parsing the literal real writer's complete frame retains the exact base ciphertext, detached tag and same digest, together with the original associated data and sender. -/
theorem encoded_initial_frame_context (body : Slice U8) (nine : body.val.length = 9)
    (tag : Array U8 16#usize) (digest : Array U8 64#usize)
    (associated : Array U8 151#usize) (sender : U64) :
    ∃ context, record.OpenFrameContext.from_frame (encoded body nine tag digest) associated sender = .ok (.Some context) ∧
      NativeRecordWrapper.PayloadView (encoded body nine tag digest) associated sender context ∧
      context.base_ciphertext.val = body.val ++ tag.val ∧ context.tag.val = tag.val ∧
      context.commitment.val = digest.val := by
  have width : (encoded body nine tag digest).val.length = 89 := encoded_length body nine tag digest
  obtain ⟨context, parsed, views⟩ := initial_frame_context (encoded body nine tag digest) associated sender (by omega)
  have fullLength : (body.val ++ tag.val ++ digest.val).length = 89 := by
    simpa only [encoded] using width
  have baseLength : (body.val ++ tag.val).length = 25 := by simp only [List.length_append, nine, tag.property]; rfl
  have baseTake : (body.val ++ tag.val ++ digest.val).take 25 = body.val ++ tag.val := by
    simpa only [baseLength] using (List.take_left (l₁ := body.val ++ tag.val) (l₂ := digest.val))
  have tagDrop : (body.val ++ tag.val).drop 9 = tag.val := by
    simpa only [nine] using (List.drop_left (l₁ := body.val) (l₂ := tag.val))
  have digestDrop : (body.val ++ tag.val ++ digest.val).drop 25 = digest.val := by
    simpa only [baseLength] using (List.drop_left (l₁ := body.val ++ tag.val) (l₂ := digest.val))
  refine ⟨context, parsed, views, ?_, ?_, ?_⟩
  · simpa only [encoded, fullLength, baseTake] using views.1
  · simpa only [encoded, fullLength, baseTake, tagDrop] using views.2.1
  · simpa only [encoded, fullLength, digestDrop] using views.2.2.1

end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_frame_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_frame_context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_write_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_write_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_commitment_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_commitment_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_aead_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_record_aead_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.encoded_initial_frame_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.encoded_initial_frame_context

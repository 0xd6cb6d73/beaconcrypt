-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinarySourceWorld
import BeaconcryptCore.Refinement.RegistrationRecords
/-! The current initial-record mutable commitment callback is normalized to the existing CTX outer hash before the literal stateful writer. This source boundary keeps writer failure/divergence and source poststates. It supplies no adaptive selected-key secrecy theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx
open BeaconcryptCore.Refinement
open RegistrationRecords
open CtxRomAuth
variable {m :Type→Type} [Monad m] [LawfulMonad m]

def key (pending :registration.ServerRecordAead) :CtxKey :=
  ⟨absBytes pending.pending.seal.material.key.bytes,by simp [absBytes]⟩

def nonce (pending :registration.ServerRecordAead) :CtxNonce :=
  ⟨absBytes pending.pending.seal.material.nonce.bytes,by simp [absBytes]⟩

def context (pending :registration.ServerRecordAead) :CtxRecordContext :=
  ⟨⟨absBytes pending.pending.seal.context.associated_data,
      pending.pending.seal.sequence.val,pending.pending.seal.context.sender_kid.val⟩,
    by simp [absBytes],pending.pending.seal.sequence.bv.isLt,pending.pending.seal.context.sender_kid.bv.isLt⟩

def hashCallback (hash :QueryImpl CtxRO m) (erased :commitment.CommitmentTranscript)
    (transcript :commitment.CommitmentTranscript) :m RegistrationNativePlatformCommitment.HashReply :=
  (fun digest=>.ok (.Some (RegistrationAuthenticationShared.digestArray digest),erased)) <$>
    hash ((),absBytes transcript.bytes)

/-- Actual source AEAD resumption supplies the exact existing CTX preimage on its retained material and context. -/
theorem commitment_input (pending :registration.ServerRecordAead) (ciphertext :Slice U8) (tag :Std.Array U8 16#usize) :
    ∃ next :registration.ServerRecordCommitment,
      pending.resume (.Some (ciphertext,tag))=.ok (.Ok next) ∧
      next.state=pending.state ∧next.pending.seal=pending.pending.seal ∧
      next.pending.ciphertext=ciphertext ∧next.pending.tag=tag ∧
      absBytes next.pending.transcript.bytes=outerInput (key pending) (nonce pending) (context pending) (absBytes tag) :=
  server_aead_reply_refines pending ciphertext tag

/-- The current mutable transcript and its erasure lead to the exact shared CTX hash, then the actual fallible writer. -/
theorem hash_then_write (hash :QueryImpl CtxRO m) (erased :commitment.CommitmentTranscript)
    (write :record_effects.RecordWriteRequest→m (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (ciphertext :Slice U8) (tag :Std.Array U8 16#usize) :
    RegistrationNativePlatformServerRecord.continueResult (pending.resume (.Some (ciphertext,tag)))
      (RegistrationNativePlatformCommitment.fromCommitment (hashCallback hash erased) write)=
      (do
        let digest←hash ((),outerInput (key pending) (nonce pending) (context pending) (absBytes tag))
        RegistrationNativePlatformServerRecord.fromWrite write
          ⟨pending.state,⟨pending.pending.seal,ciphertext,tag,RegistrationAuthenticationShared.digestArray digest⟩⟩) :=by
  obtain ⟨next,resumed,stateEq,sealEq,cipherEq,tagEq,inputEq⟩:=commitment_input pending ciphertext tag
  rw [resumed]
  simp only [RegistrationNativePlatformServerRecord.continueResult,RegistrationNativePlatformCommitment.normalize,
    hashCallback,bind_map_left]
  rw [inputEq]
  apply bind_congr
  intro digest
  simp only [bind_tc_ok]
  change RegistrationNativePlatformServerRecord.fromWrite write
    ⟨next.state,⟨next.pending.seal,next.pending.ciphertext,next.pending.tag,RegistrationAuthenticationShared.digestArray digest⟩⟩=_
  rw [stateEq,sealEq,cipherEq,tagEq]

omit [LawfulMonad m] in
/-- Writer requests and the complete actual writer continuation ignore already-consumed target material. -/
theorem write_material (write :record_effects.RecordWriteRequest→m (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordWrite) (replacement :ratchet.RatchetMaterial) :
    RegistrationNativePlatformServerRecord.fromWrite write
      {pending with pending:={pending.pending with «seal»:={pending.pending.seal with material:=replacement}}}=
      RegistrationNativePlatformServerRecord.fromWrite write pending :=by
  unfold RegistrationNativePlatformServerRecord.fromWrite
  have requested:registration.ServerRecordWrite.request
      {pending with pending:={pending.pending with «seal»:={pending.pending.seal with material:=replacement}}}=pending.request:=rfl
  rw [requested]
  apply congrArg (RegistrationNativePlatformServerRecord.continueWith pending.request)
  funext request
  apply bind_congr
  intro result
  cases result with
  | fail error=>rfl
  | div=>rfl
  | ok reply=>
    simp only [bind_tc_ok,RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_key_material]

def bodySlice (bytes :Pqxdh.Bytes) (fits :bytes.length≤Usize.max) :Slice U8 :=
  ⟨bytes.map ProtocolComposition.concreteByte,by simpa only [List.length_map] using fits⟩

def tagArray (bytes :Pqxdh.Bytes) (width :bytes.length=16) :Std.Array U8 16#usize :=
  ⟨bytes.map ProtocolComposition.concreteByte,by simpa only [List.length_map,UScalar.ofNatCore_val_eq] using width⟩

def base (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (pending :registration.ServerRecordAead) (plaintext :Slice U8) :Pqxdh.Bytes×Pqxdh.Bytes :=
  source.crypto.aeadSeal (key pending).toList (nonce pending).toList
    (context pending).ad.bytes (TranscriptAuthParts.absSlice plaintext)

variable [primitive :AdapterSealPrimitive.Operations]

omit [LawfulMonad m] in
/-- Existing primitive tag width and source-slice admission give the exact actual detached conversion. -/
theorem encrypt_typed (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure :primitive.Error)
    (pending :registration.ServerRecordAead) (plaintext :Slice U8)
    (fits :(base source pending plaintext).1.length≤Usize.max) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSeal.encrypt source failure
      pending.pending.seal.material.key.bytes pending.pending.seal.material.nonce.bytes plaintext
      pending.pending.seal.context.associated_data=
      (pure (.ok (.Some (bodySlice (base source pending plaintext).1 fits,
        tagArray (base source pending plaintext).2 (source.crypto.aeadSeal_tag_length _ _ _ _)))) :m (RustM AdapterSealNative.Output)) :=by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.encrypt,
    RegistrationNativePlatformSourceSeal.detached,RegistrationRecordPrimitives.sealedBytes,
    source.crypto.aeadSeal_tag_length,_root_.dite_true,RegistrationAuthenticationShared.openedBytes]
  change (source.crypto.aeadSeal (absBytes pending.pending.seal.material.key.bytes)
    (absBytes pending.pending.seal.material.nonce.bytes) (absBytes pending.pending.seal.context.associated_data)
    (TranscriptAuthParts.absSlice plaintext)).1.length≤Usize.max at fits
  rw [dite_eq_left fits]
  rfl

/-- The source writer consumes the returned CTX record; oversized hypothetical records refuse at the same native byte representation. -/
def fromRecord (write :record_effects.RecordWriteRequest→m (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (record :CtxRomRecord) :m (RustM RegistrationServerRecordExecutor.Result) :=
  match RegistrationRecordPrimitives.sealedBytes (some (record.body,record.tag)) with
  | .None=>pure (.ok (.Err pending.state.candidate.previous_state))
  | .Some (ciphertext,tag)=>RegistrationNativePlatformServerRecord.fromWrite write
      ⟨pending.state,⟨pending.pending.seal,ciphertext,tag,RegistrationAuthenticationShared.digestArray record.commit⟩⟩

/-- At the actual AEAD boundary, admitted native ciphertext followed by the current mutable hash and writer equals the existing typed CTX seal and the same writer. -/
theorem plaintext_ctx (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure :primitive.Error)
    (hash :QueryImpl CtxRO m) (erased :commitment.CommitmentTranscript)
    (write :record_effects.RecordWriteRequest→m (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (plaintext :Slice U8)
    (fits :(base source pending plaintext).1.length≤Usize.max) :
    (do
      let result←RegistrationNativePlatformPublicAdapterInitialPayloadSeal.encrypt source failure
        pending.pending.seal.material.key.bytes pending.pending.seal.material.nonce.bytes plaintext
        pending.pending.seal.context.associated_data
      RegistrationNativePlatformServerRecord.continueResult (do let reply←result;pending.resume reply)
        (RegistrationNativePlatformCommitment.fromCommitment (hashCallback hash erased) write))=
      (do
        let record←simulateQ hash (ctxSeal source.crypto (key pending)
          ⟨nonce pending,context pending,TranscriptAuthParts.absSlice plaintext⟩)
        fromRecord write pending record) :=by
  rw [encrypt_typed source failure pending plaintext fits]
  simp only [pure_bind,bind_tc_ok]
  rw [hash_then_write]
  have tagBytes:absBytes (tagArray (base source pending plaintext).2 (source.crypto.aeadSeal_tag_length _ _ _ _))=(base source pending plaintext).2:=by
    simp [tagArray,absBytes,List.map_map,Function.comp_def]
  simp only [ctxSeal,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,bind_assoc,pure_bind]
  rw [tagBytes]
  apply bind_congr
  intro digest
  change _=fromRecord write pending ⟨(base source pending plaintext).1,(base source pending plaintext).2,_,digest⟩
  have width:(base source pending plaintext).2.length=16:=source.crypto.aeadSeal_tag_length _ _ _ _
  simp only [fromRecord,RegistrationRecordPrimitives.sealedBytes,dite_eq_left width,
    RegistrationAuthenticationShared.openedBytes,dite_eq_left fits]
  rfl

/-- The actual fallible prefix allocation precedes any CTX call; a missing joined plaintext follows the source abort continuation. -/
def prepare {E :Type} (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (previous :pqxdh.ServerState) (plaintext :record_effects.SealPlaintextRequest)
    (next :Slice U8→m (RustM RegistrationServerRecordExecutor.Result)) :m (RustM RegistrationServerRecordExecutor.Result) :=
  match plaintext with
  | .Single bytes=>next bytes
  | .Prefixed header application=>do
    let result←(AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run
    match result with
    | .fail error=>pure (.fail error)
    | .div=>pure .div
    | .ok none=>pure (.ok (.Err previous))
    | .ok (some bytes)=>next bytes

/-- The complete current source AEAD/commitment/writer callback lowers to CTX after its unchanged allocation, using only the existing primitive length and conversion contracts. -/
theorem fromAead_ctx {E :Type} (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view :RegistrationNativePlatformSourceSeal.KeyView)
    (converted :RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure :primitive.Error)
    (length :RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (hash :QueryImpl CtxRO m) (erased :commitment.CommitmentTranscript)
    (write :record_effects.RecordWriteRequest→m (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSealLower.sealing source view failure allocation)
      (hashCallback hash erased) write pending=
      prepare allocation pending.state.candidate.previous_state
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
        (fun plaintext=>do
          let record←simulateQ hash (ctxSeal source.crypto (key pending)
            ⟨nonce pending,context pending,TranscriptAuthParts.absSlice plaintext⟩)
          fromRecord write pending record) :=by
  have fits:(plaintext :Slice U8)→(base source pending plaintext).1.length≤Usize.max:=fun plaintext=>
    (length _ _ _ _).trans (by simpa only [TranscriptAuthParts.absSlice,List.length_map] using plaintext.property)
  unfold RegistrationNativePlatformSourceRecord.fromAeadWithHash
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSource.aead_request]
  simp only [RegistrationNativePlatformServerRecord.continueWith]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.source_program source view converted,
    RegistrationNativePlatformPublicAdapterInitialPayloadSeal.program_real]
  cases prefixRun:pending.pending.seal.context.prefix with
  | none=>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext,prefixRun,
      RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal,prepare]
    exact plaintext_ctx source failure hash erased write pending _ (fits _)
  | some header=>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext,prefixRun,
      RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal,prepare,bind_assoc]
    apply bind_congr
    intro joined
    cases joined with
    | fail error=>simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext,
        pure_bind,bind_tc_fail,RegistrationNativePlatformServerRecord.continueResult]
    | div=>simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext,
        pure_bind,bind_tc_div,RegistrationNativePlatformServerRecord.continueResult]
    | ok optional=>
      cases optional with
      | none=>
        simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext,pure_bind,bind_tc_ok]
        rw [RegistrationNativePlatformPublicAdapterInitialPayloadSource.seal_refused]
        rfl
      | some plaintext=>
        exact plaintext_ctx source failure hash erased write pending plaintext (fits plaintext)

/-- The CTX writer continuation keeps only fields that the actual source reads after material consumption. -/
structure Post where
  state :registration.ServerRecordState
  advanced :ratchet.concrete.ConcreteRatchetKernel
  context :record_effects.SealFrameContext
  logical :ratchet.control.SendKey
  sequence :U64

def Post.ofPending (pending :registration.ServerRecordAead) :Post :=
  ⟨pending.state,pending.pending.seal.advanced,pending.pending.seal.context,
    pending.pending.seal.logical,pending.pending.seal.sequence⟩

def Post.pending (post :Post) (placeholder :ratchet.RatchetMaterial) :registration.ServerRecordAead :=
  ⟨post.state,⟨⟨post.advanced,post.context,post.logical,post.sequence,placeholder⟩⟩⟩

omit [LawfulMonad m] primitive in
/-- Every returned typed record is consumed identically after replacing the already-consumed target key/nonce with any placeholder. -/
theorem fromRecord_post (write :record_effects.RecordWriteRequest→m (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (placeholder :ratchet.RatchetMaterial) (record :CtxRomRecord) :
    fromRecord write ((Post.ofPending pending).pending placeholder) record=fromRecord write pending record :=by
  unfold fromRecord
  cases converted:RegistrationRecordPrimitives.sealedBytes (some (record.body,record.tag)) with
  | none=>rfl
  | some pair=>exact write_material write ⟨pending.state,⟨pending.pending.seal,pair.1,pair.2,RegistrationAuthenticationShared.digestArray record.commit⟩⟩ placeholder

/-- The actual complete source callback also admits a post-CTX continuation whose retained state has no target material field. -/
theorem fromAead_ctx_redacted {E :Type} (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view :RegistrationNativePlatformSourceSeal.KeyView)
    (converted :RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure :primitive.Error)
    (length :RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (hash :QueryImpl CtxRO m) (erased :commitment.CommitmentTranscript)
    (write :record_effects.RecordWriteRequest→m (RustM (core.option.Option (Slice U8))))
    (pending :registration.ServerRecordAead) (placeholder :ratchet.RatchetMaterial) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSealLower.sealing source view failure allocation)
      (hashCallback hash erased) write pending=
      prepare allocation pending.state.candidate.previous_state
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
        (fun plaintext=>do
          let record←simulateQ hash (ctxSeal source.crypto (key pending)
            ⟨nonce pending,context pending,TranscriptAuthParts.absSlice plaintext⟩)
          fromRecord write ((Post.ofPending pending).pending placeholder) record) :=by
  rw [fromAead_ctx source view converted failure length]
  apply congrArg (prepare allocation pending.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context))
  funext plaintext
  apply bind_congr
  intro record
  exact (fromRecord_post write pending placeholder record).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.commitment_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.commitment_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hash_then_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hash_then_write

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.write_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.write_material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.encrypt_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.encrypt_typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.plaintext_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.plaintext_ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx_redacted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx_redacted

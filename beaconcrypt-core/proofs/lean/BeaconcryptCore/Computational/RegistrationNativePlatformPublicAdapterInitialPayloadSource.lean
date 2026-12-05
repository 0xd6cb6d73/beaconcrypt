-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Extraction
/-! The source registration response drops application bytes after the record writer. Equal application lengths and a coupled post-seal record state yield the same subsequent source signing/publication state, including every refusal. This local fact does not supply the cryptographic coupling itself. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource

/-- The public equal-byte-length condition gives equal actual source length reads. -/
theorem length_read_eq (left right :Slice U8) (same :left.length=right.length) :
    core.slice.Slice.len left=core.slice.Slice.len right :=
  congrArg (fun length :Usize=>RustM.ok length) (UScalar.eq_of_val_eq same)

def sealPlaintext (context :record_effects.SealFrameContext) :record_effects.SealPlaintextRequest :=
  match context.prefix with
  | .None=>.Single context.plaintext
  | .Some header=>.Prefixed header context.plaintext

/-- The real initial-record encryption request contains exactly the retained application slice, with the retained assigned-ID prefix when present. -/
theorem aead_request (pending :registration.ServerRecordAead) :
    pending.request=.ok
      ⟨pending.pending.seal.material.key.bytes,pending.pending.seal.material.nonce.bytes,
        pending.pending.seal.context.associated_data,sealPlaintext pending.pending.seal.context⟩ :=by
  cases choice:pending.pending.seal.context.prefix <;>
    simp [registration.ServerRecordAead.request,record_effects.SealAead.request,
      ratchet.concrete.SendSeal.impl.material,ratchet.concrete.SendSeal.impl.context,
      ratchet.RatchetMaterial.impl.key,ratchet.RatchetMaterial.impl.nonce,
      ratchet.RatchetKey.as_bytes,ratchet.RatchetNonce.as_bytes,
      record_effects.SealFrameContext.plaintext_request,sealPlaintext,choice]

/-- The record-effect pending state still retains application bytes privately until the writer completes. -/
def writePlaintext (pending :record_effects.SealWrite) (plaintext :Slice U8) :record_effects.SealWrite :=
  {pending with «seal»:={pending.seal with context:={pending.seal.context with plaintext:=plaintext}}}

/-- Actual record completion removes the retained plaintext context, on both successful and refused writes. -/
theorem finish_plaintext (pending :record_effects.SealWrite) (plaintext :Slice U8)
    (ciphertext :core.option.Option (Slice U8)) :
    record_effects.SealWrite.finish (writePlaintext pending plaintext) ciphertext=
      record_effects.SealWrite.finish pending ciphertext :=rfl

/-- The completed writer result also forgets the target record's retained key/nonce material. This is a logical source-field statement. -/
theorem finish_key_material (pending :record_effects.SealWrite) (material :ratchet.RatchetMaterial)
    (ciphertext :core.option.Option (Slice U8)) :
    record_effects.SealWrite.finish {pending with «seal»:={pending.seal with material:=material}} ciphertext=
      record_effects.SealWrite.finish pending ciphertext :=rfl

/-- The actual source writer continuation consults application length, then removes the application from the signing state. -/
theorem write_equal_length (candidate :pqxdh.ServerRegistrationCandidate) (binding :session.CompletedRegistrationBinding)
    (pending :record_effects.SealWrite) (left right :Slice U8)
    (same :core.slice.Slice.len left=core.slice.Slice.len right)
    (ciphertext :core.option.Option (Slice U8)) :
    registration.ServerRecordWrite.resume ⟨⟨candidate,binding,left⟩,pending⟩ ciphertext=
      registration.ServerRecordWrite.resume ⟨⟨candidate,binding,right⟩,pending⟩ ciphertext :=by
  simp only [registration.ServerRecordWrite.resume,same]

/-- A key-free writer suffix may use a public placeholder for the already-consumed target material. -/
theorem write_key_material (state :registration.ServerRecordState) (pending :record_effects.SealWrite)
    (material :ratchet.RatchetMaterial) (ciphertext :core.option.Option (Slice U8)) :
    registration.ServerRecordWrite.resume ⟨state,{pending with «seal»:={pending.seal with material:=material}}⟩ ciphertext=
      registration.ServerRecordWrite.resume ⟨state,pending⟩ ciphertext :=by
  simp only [registration.ServerRecordWrite.resume,finish_key_material]

/-- Both retained copies may differ: the source length check is the sole remaining dependence at this boundary. -/
theorem write_plaintext_equal_length (candidate :pqxdh.ServerRegistrationCandidate) (binding :session.CompletedRegistrationBinding)
    (pending :record_effects.SealWrite) (left right :Slice U8)
    (same :core.slice.Slice.len left=core.slice.Slice.len right)
    (ciphertext :core.option.Option (Slice U8)) :
    registration.ServerRecordWrite.resume ⟨⟨candidate,binding,left⟩,writePlaintext pending left⟩ ciphertext=
      registration.ServerRecordWrite.resume ⟨⟨candidate,binding,right⟩,writePlaintext pending right⟩ ciphertext :=by
  simp only [registration.ServerRecordWrite.resume,finish_plaintext,same]

/-- A refused record writer returns the exact earlier Server control, for either retained plaintext. -/
theorem writer_refused (pending :registration.ServerRecordWrite) :
    pending.resume .None=.ok (.Err pending.state.candidate.previous_state) :=by
  simp [registration.ServerRecordWrite.resume,record_effects.SealWrite.finish,
    ratchet.concrete.SendSeal.finish,ratchet.control.finish_send,pqxdh.server_abort_candidate]
  split <;>rfl

/-- The actual source hash, signature and response-writer refusals preserve the phase's previous control. -/
theorem publication_refusals (hashed :registration.ServerResponseHash)
    (signing :registration.ServerResponseSigning) (ready :registration.ServerResponseReady) :
    hashed.resume .None=.ok (.Err hashed.candidate.previous_state) ∧
    signing.resume .None=.ok (.Err signing.candidate.previous_state) ∧
    ready.publish (.None :core.option.Option (Slice U8))=.ok (.Err ready.candidate.previous_state) :=
  ⟨rfl,rfl,rfl⟩

/-- Missing initial/ratchet KDF replies refuse before a payload ciphertext is published. -/
theorem kdf_refusals (initial :registration.ServerInitialKdf) (ratchet :registration.ServerInitialSeal) :
    initial.resume .None=.ok (.Err initial.candidate.previous_state) ∧
    ratchet.resume .None=.ok (.Err ratchet.state.candidate.previous_state) :=⟨rfl,rfl⟩

/-- AEAD failure aborts to the actual earlier control instead of publishing any application output. -/
theorem seal_refused (pending :registration.ServerRecordAead) :
    pending.resume .None=.ok (.Err pending.state.candidate.previous_state) :=by
  simp [registration.ServerRecordAead.resume,record_effects.SealAead.resume,
    record_effects.reject_send,ratchet.concrete.SendSeal.finish,ratchet.control.finish_send,pqxdh.server_abort_candidate]
  split <;>rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.length_read_eq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.length_read_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.finish_plaintext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.finish_plaintext
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_equal_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_equal_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_plaintext_equal_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_plaintext_equal_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.writer_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.writer_refused
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.publication_refusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.publication_refusals
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.kdf_refusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.kdf_refusals
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.seal_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.seal_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.finish_key_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.finish_key_material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.aead_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.aead_request

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_key_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.write_key_material

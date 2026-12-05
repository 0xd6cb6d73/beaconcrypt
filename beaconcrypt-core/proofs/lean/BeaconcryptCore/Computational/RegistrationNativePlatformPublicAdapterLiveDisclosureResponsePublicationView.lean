-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformResponsePublicationConcrete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack
/-! A successful actual dynamic response publication has one single decoded view retaining every candidate field and the actual ciphertext. The comparison with the free publisher is only a successful data-provenance cut; no failing writer, source state or probability distribution is replaced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView
open BeaconcryptCore.Refinement
open RegistrationWorldServerPublication (ready signing program continueWith continueResult)
variable {Encoded S P E : Type}

def Fields (pending : registration.ServerResponseHash) (view : registration.SignedResponseView) : Prop :=
  view.identity_key = pending.candidate.server_identity_public_key ∧
    view.ephemeral_key = pending.candidate.ephemeral_public_key ∧
    view.kem_cipher_text = pending.candidate.kem_ciphertext ∧ view.key_id = pending.candidate.key_id ∧
    view.application_ciphertext = pending.ciphertext

private theorem ready_view (encode : registration.SignedResponseView → core.option.Option Encoded)
    (pending : registration.ServerResponseReady) (published : registration.PublishedServerResponse Encoded)
    (supported : .ok (.Ok published) ∈ support (ready encode pending)) :
    ∃ view, encode view = .Some published.encoded ∧
      view.identity_key = pending.candidate.server_identity_public_key ∧
      view.ephemeral_key = pending.candidate.ephemeral_public_key ∧ view.kem_cipher_text = pending.candidate.kem_ciphertext ∧
      view.key_id = pending.candidate.key_id ∧ view.application_ciphertext = pending.ciphertext := by
  let view : registration.SignedResponseView := ⟨pending.candidate.server_identity_public_key,
    pending.candidate.ephemeral_public_key, pending.candidate.kem_ciphertext, pending.candidate.key_id, pending.ciphertext, pending.signature⟩
  have message : pending.message = .ok view := rfl
  simp only [ready, message, continueWith, mem_support_pure_iff] at supported
  rw [RegistrationPublication.server_publication_refines] at supported
  cases encoded : encode view with
  | none => simp only [encoded] at supported; cases supported
  | some bytes =>
    simp only [encoded, RustM.ok.injEq, core.result.Result.Ok.injEq] at supported
    cases supported
    exact ⟨view, encoded, rfl, rfl, rfl, rfl, rfl⟩

private theorem signing_view (encode : registration.SignedResponseView → core.option.Option Encoded)
    (payload : MldsaTranscriptAuth.Payload) (digest : CtxRomAuth.CtxDigest)
    (pending : registration.ServerResponseSigning) (published : registration.PublishedServerResponse Encoded)
    (supported : .ok (.Ok published) ∈ support (signing encode payload digest pending)) :
    ∃ view, encode view = .Some published.encoded ∧
      view.identity_key = pending.candidate.server_identity_public_key ∧
      view.ephemeral_key = pending.candidate.ephemeral_public_key ∧ view.kem_cipher_text = pending.candidate.kem_ciphertext ∧
      view.key_id = pending.candidate.key_id ∧ view.application_ciphertext = pending.ciphertext := by
  have request : pending.request = .ok ⟨pending.binding.server_pin.public_key, .Server, pending.input, authentication.SIGNING_CONTEXT⟩ := rfl
  simp only [signing, request, continueWith, mem_support_bind_iff] at supported
  obtain ⟨signature, _signed, continued⟩ := supported
  cases signature with
  | none => simp only [registration.ServerResponseSigning.resume, continueResult] at continued; cases continued
  | some signature =>
    obtain ⟨reply, admitted, retained⟩ := RegistrationPublication.server_signature_admission_refines pending signature
    rw [admitted] at continued
    cases reply with
    | Err previous => simp only [continueResult, mem_support_pure_iff] at continued; cases continued
    | Ok current =>
      obtain ⟨view, encoded, identity, ephemeral, kem, key, ciphertext⟩ := ready_view encode current published continued
      rw [retained.1] at identity ephemeral kem key
      rw [retained.2.2.2.1] at ciphertext
      exact ⟨view, encoded, identity, ephemeral, kem, key, ciphertext⟩

/-- Every successful complete free response publisher encodes one view with all five source-owned fields together. -/
theorem program_view (encode : registration.SignedResponseView → core.option.Option Encoded)
    (pending : registration.ServerResponseHash) (published : registration.PublishedServerResponse Encoded)
    (supported : .ok (.Ok published) ∈ support (program encode pending)) :
    ∃ view, encode view = .Some published.encoded ∧ Fields pending view := by
  obtain ⟨request, requested, _bytes⟩ := RegistrationPublication.server_hash_request_refines pending
  simp only [program, requested, continueWith, mem_support_bind_iff] at supported
  obtain ⟨digest, _hashed, continued⟩ := supported
  obtain ⟨current, resumed, candidate, _binding, _kernel, ciphertext, _input, _request⟩ :=
    RegistrationPublication.server_response_hash_refines pending (RegistrationAuthenticationShared.digestArray digest)
  rw [resumed] at continued
  obtain ⟨view, encoded, identity, ephemeral, kem, key, sealed⟩ := signing_view encode _ digest current published continued
  rw [candidate] at identity ephemeral kem key
  rw [ciphertext] at sealed
  exact ⟨view, encoded, identity, ephemeral, kem, key, sealed⟩

private theorem map_apply {X Y T : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT T m X) (before : T) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
private theorem pack_lift {A : Type} (work : StateT P ProbComp A) (before : S × P) :
    (RegistrationNativePlatformPackedState.pack (StateT.lift work : StateT S (StateT P ProbComp) A)).run before =
      (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (((StateT.lift work : StateT S (StateT P ProbComp) A).run before.1).run before.2) = _
  rw [StateT.run_lift]
  simp only [bind_pure_comp, StateT.run_map, Functor.map_map]

/-- The complete actual stateful hash/sign/serializer publisher supplies that same full decoded Response, keeping both source and platform poststates. -/
theorem source_program
    (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (impl : QueryImpl RegistrationSigningShared.Spec (StateT S (StateT P ProbComp)))
    (pending : registration.ServerResponseHash) (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
    (before after : S) (previous next : P)
    (supported : ((.ok (.Ok published), after), next) ∈ support
      (((RegistrationNativePlatformServerPublication.program impl
        (fun view => StateT.lift (RegistrationNativePlatformSourceCompletion.encodeWith
          (RegistrationNativePlatformConcreteSource.writer reserve) view)) pending).run before).run previous)) :
    ∃ view, RegistrationNativePlatformConcreteSource.wire.encodeResponse view = .Some (TranscriptAuthParts.absSlice published.encoded) ∧
      Fields pending view ∧ RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket view) := by
  have encoding : ∀ view bytes,
      RegistrationNativePlatformResponsePublicationSupport.Possible
        (RegistrationNativePlatformPackedState.pack (StateT.lift (RegistrationNativePlatformSourceCompletion.encodeWith
          (RegistrationNativePlatformConcreteSource.writer reserve) view) : StateT S (StateT P ProbComp) _)) (.ok (.Some bytes)) →
      RegistrationNativePlatformResponsePublicationConcrete.vectorEncode view = .Some bytes := by
    intro view bytes possible
    obtain ⟨earlier, later, called⟩ := possible
    rw [pack_lift, support_map] at called
    obtain ⟨actual, source, returned⟩ := called
    exact RegistrationNativePlatformResponsePublicationConcrete.source_writer reserve view earlier.2 actual source bytes (congrArg Prod.fst returned)
  have possible : RegistrationNativePlatformResponsePublicationSupport.Possible
      (RegistrationNativePlatformServerPublication.program (fun q => RegistrationNativePlatformPackedState.pack (impl q))
        (fun view => RegistrationNativePlatformPackedState.pack (StateT.lift (RegistrationNativePlatformSourceCompletion.encodeWith
          (RegistrationNativePlatformConcreteSource.writer reserve) view) : StateT S (StateT P ProbComp) _)) pending) (.ok (.Ok published)) := by
    rw [← RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack]
    refine ⟨(before, previous), (after, next), ?_⟩
    simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map]
    exact ⟨((.ok (.Ok published), after), next), supported, rfl⟩
  have replay := RegistrationNativePlatformResponsePublicationSupport.program
    (fun q => RegistrationNativePlatformPackedState.pack (impl q))
    (fun view => RegistrationNativePlatformPackedState.pack (StateT.lift (RegistrationNativePlatformSourceCompletion.encodeWith
      (RegistrationNativePlatformConcreteSource.writer reserve) view) : StateT S (StateT P ProbComp) _))
    RegistrationNativePlatformResponsePublicationConcrete.vectorEncode encoding pending published possible
  obtain ⟨view, encoded, fields⟩ := program_view RegistrationNativePlatformResponsePublicationConcrete.vectorEncode pending published replay
  have written := RegistrationNativePlatformResponsePublicationConcrete.wire_encoding view published.encoded encoded
  exact ⟨view, written, fields, RegistrationNativePlatformConcreteSource.response_readback view _ written⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.source_program

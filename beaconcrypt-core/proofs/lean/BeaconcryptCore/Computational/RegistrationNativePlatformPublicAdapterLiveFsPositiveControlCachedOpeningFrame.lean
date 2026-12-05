-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCachedPreparedPrefix
/-! The same actual cached response parses into its exact original body, tag and commitment under the descriptor's associated data and sender. The retained shared-cache query uses those same parsed fields and actual first-cell material. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Exact same-response field projection supplies the real opening parser and its own retained CTX lookup, without a separate record or hash witness. -/
theorem cached_response_opening_frame
    (descriptor : RegistrationBoundKeySchedule.PublicInitial) (bytes : alloc.vec.Vec U8)
    (after : StateH n source P KemSK) (one : descriptor.application.val.length = 1)
    (supported : BuildCommitmentFields descriptor bytes after) :
    ∃ (packet : registration.SignedResponseView) (header : Array U8 8#usize)
      (digest : CtxRomAuth.CtxDigest) (context : record.OpenFrameContext),
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket packet) ∧
      record.OpenFrameContext.from_frame packet.application_ciphertext descriptor.binding.associated_data
        descriptor.candidate.server_identity_key_id = .ok (.Some context) ∧
      context.base_ciphertext.val = header.val ++ descriptor.application.val ++ (Array.repeat 16#usize 0#u8).val ∧
      context.tag = Array.repeat 16#usize 0#u8 ∧
      context.commitment = RegistrationAuthenticationShared.digestArray digest ∧
      context.associated_data = descriptor.binding.associated_data ∧
      context.sender_kid = descriptor.candidate.server_identity_key_id ∧
      PqxdhRefinement.absBytes header = Pqxdh.LE64 descriptor.candidate.key_id.val ∧
      let material := RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (controlCell 1))
      sharedCacheH after ((), Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes material.key.bytes, PqxdhRefinement.absBytes material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes context.associated_data, 1, context.sender_kid.val⟩
        (PqxdhRefinement.absBytes context.tag)) = some digest := by
  obtain ⟨pending, header, completed, digest, packet, _state, material, sequence, _plaintext,
    _encoding, _prefixed, associated, sender, headerBytes, _candidate, _binding, frame, cached,
    fields, decoded⟩ := supported
  obtain ⟨context, parsed, views, base, tag, commitment⟩ := published_initial_frame_context completed packet
    header descriptor.application one digest frame fields descriptor.binding.associated_data
    descriptor.candidate.server_identity_key_id
  have tagEq : context.tag = Array.repeat 16#usize 0#u8 := Subtype.ext tag
  have commitmentEq : context.commitment = RegistrationAuthenticationShared.digestArray digest := Subtype.ext commitment
  refine ⟨packet, header, digest, context, decoded, parsed, base, tagEq, commitmentEq,
    views.2.2.2.1, views.2.2.2.2, headerBytes, ?_⟩
  rw [material, sequence, associated, sender] at cached
  dsimp only
  rw [views.2.2.2.1, views.2.2.2.2, tagEq]
  exact cached

/-- The original first-record plaintext retains the complete key-id prefix and returns exactly its same one-byte application after all eight bytes are removed. -/
theorem response_plaintext_header (header : Array U8 8#usize) (application : Slice U8)
    (one : application.val.length = 1) (key : U64)
    (headerBytes : PqxdhRefinement.absBytes header = Pqxdh.LE64 key.val) :
    let plaintext := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined header application one
    8 < plaintext.val.length ∧
      (plaintext.val.take 8).map PqxdhRefinement.absByte = Pqxdh.LE64 key.val ∧
      plaintext.drop 8#usize = application := by
  dsimp only
  have width : header.val.length = 8 := header.property
  have takeHeader : (header.val ++ application.val).take 8 = header.val :=
    List.take_left' width
  refine ⟨?_, ?_, ?_⟩
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined,
      List.length_append, header.property, one]
    decide
  · change ((header.val ++ application.val).take 8).map PqxdhRefinement.absByte = _
    rw [takeHeader]
    exact headerBytes
  · apply Subtype.ext
    change (header.val ++ application.val).drop 8 = application.val
    exact List.drop_left' width

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_response_opening_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_response_opening_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.response_plaintext_header' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.response_plaintext_header

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlMetadataSeededPublication
/-! Actual selected-token metadata fixes the challenge ciphertext and generated ephemeral key in the same returned Build response. All statements retain the existing response readback and complete reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- The same decoded packet’s selected Ready retains its actual challenge ciphertext and generated ephemeral key. -/
theorem control_packet_candidate_ready_cipher
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (metadata : ControlPacketCandidateReady initial prepared identity keys ready) :
    let cfg := controlRuntime initial prepared
    ready.agreement.pending.kem_ciphertext = PqxdhAcceptedRegistration.ciphertextArray cfg.challenge ∧
      ∃ scalar, ready.agreement.pending.ephemeral_public_key =
        PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) := by
  obtain ⟨registration, _parsed, selected⟩ := metadata
  exact (control_server_candidate_ready_fields initial prepared registration ready.agreement.binding ready selected).2.2

/-- The literal response readback keeps the same token’s challenge ciphertext, original ephemeral key and actual binding identity. -/
theorem control_response_challenge_fields
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (current : pqxdh.ServerState) (next : U64) (binding : pqxdh.ServerBinding)
    (root : PqxdhSecretInputKdf.RootOutput) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source Unit Unit)
    (metadata : ControlPacketCandidateReady initial prepared identity keys ready)
    (candidate : descriptor.candidate = completionCandidate current next ready.agreement.pending binding)
    (response : BuildResponseFields (controlRuntime initial prepared).setup.source root descriptor bytes after) :
    let cfg := controlRuntime initial prepared
    ∃ (view : registration.SignedResponseView) (scalar : PqxdhJointGapDh.ScalarBytes),
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket view) ∧
      view.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray cfg.challenge ∧
      view.ephemeral_key = PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) ∧
      view.identity_key = binding.identity_public_key ∧ view.key_id = next ∧
      view.application_ciphertext.val.length = 89 := by
  obtain ⟨ciphertext, scalar, ephemeral⟩ := control_packet_candidate_ready_cipher initial prepared identity keys ready metadata
  obtain ⟨view, decoded, identityField, ephemeralField, cipherField, keyField, length⟩ :=
    build_response_readback (controlRuntime initial prepared).setup.source root descriptor bytes after response
  refine ⟨view, scalar, decoded, ?_, ?_, ?_, ?_, length⟩
  · rw [cipherField, candidate]
    exact ciphertext
  · rw [ephemeralField, candidate]
    exact ephemeral
  · rw [identityField, candidate]
    rfl
  · rw [keyField, candidate]
    rfl

/-- Response ephemeral bytes and the original ordered root request retain the same generated scalar and pre-clear candidate. -/
theorem control_response_original_root_fields
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (current : pqxdh.ServerState) (next : U64) (binding : pqxdh.ServerBinding)
    (root : PqxdhSecretInputKdf.RootOutput) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source Unit Unit)
    (metadata : ControlPacketCandidateReady initial prepared identity keys ready)
    (candidateEq : descriptor.candidate = completionCandidate current next ready.agreement.pending binding)
    (response : BuildResponseFields (controlRuntime initial prepared).setup.source root descriptor bytes after) :
    let cfg := controlRuntime initial prepared
    ∃ (view : registration.SignedResponseView) (registration : pqxdh.VerifiedInitKex)
      (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : pqxdh.PendingServerRegistration),
      RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice bytes) = some (RegistrationNativeWire.responsePacket view) ∧
      PqxdhHeadlineBridges.typedVerified registration = (identity, keys) ∧
      ready.agreement.pending = {candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
          candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
          ready.agreement.binding⟩ RegistrationNativeSecretWord.Word.atom ∧
      candidate.server_binding = ready.agreement.binding.server_pin.binding ∧
      view.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray cfg.challenge ∧
      view.ephemeral_key = PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar) ∧
      absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          initial.created.seed registration.beacon_prekey_public_key))
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          scalar registration.beacon_identity_public_key))
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          scalar registration.beacon_prekey_public_key))
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
          scalar registration.beacon_one_time_public_key))
        (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) := by
  obtain ⟨registration, parsed, state, scalar, _bound, candidate, pending, reference, _admitted, fields⟩ := metadata
  obtain ⟨view, decoded, _identityField, ephemeralField, cipherField, _keyField, _length⟩ :=
    build_response_readback (controlRuntime initial prepared).setup.source root descriptor bytes after response
  refine ⟨view, registration, scalar, candidate, decoded, parsed, pending, reference, fields.1, ?_, ?_, fields.2.2.2.2⟩
  · rw [cipherField, candidateEq]
    exact (congrArg (fun value => value.kem_ciphertext) pending).trans fields.2.2.1
  · rw [ephemeralField, candidateEq]
    exact (congrArg (fun value => value.ephemeral_public_key) pending).trans fields.2.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_packet_candidate_ready_cipher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_packet_candidate_ready_cipher
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_challenge_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_challenge_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_original_root_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_original_root_fields

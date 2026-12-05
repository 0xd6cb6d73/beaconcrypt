-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInitialShape
/-! The actual first derivation reaches only the original commitment gate and retains every public frame field. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

theorem first_begin_open (send receive next : RatchetChain) (material : RatchetMaterial)
    (context : record.OpenFrameContext) :
    record.begin_open (RawCtxInterpretedOpening.toNative
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)) = (do
      let transcript ← commitment.build_commitment_transcript material.key.bytes material.nonce.bytes
        context.associated_data context.tag 1#u64 context.sender_kid
      .ok (.OpenCommitmentRequested ⟨RawCtxInterpretedOpening.toNative
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context), transcript⟩)) := by
  have selected : ReceiveOpen.material (RawCtxInterpretedOpening.toNative
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)) = .ok (.Some material) := by
    rw [RawCtxInterpretedOpening.native_material]
    rfl
  have sequence : ReceiveOpen.sequence (RawCtxInterpretedOpening.toNative
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)) = .ok 1#u64 := by
    rw [RawCtxInterpretedOpening.native_sequence]
    rfl
  simp only [record.begin_open, selected, bind_tc_ok, ReceiveOpen.impl.context,
    RatchetMaterial.impl.key, RatchetMaterial.impl.nonce, RatchetKey.as_bytes, RatchetNonce.as_bytes, sequence]
  rfl

theorem beacon_record_resume (agreement : agreement.BeaconAgreement) (send receive : RatchetChain)
    (context : record.OpenFrameContext) (response : RatchetKdfResponse) :
    (beaconRecordKdf agreement send receive context).resume (.Some response) = (do
      let transcript ← commitment.build_commitment_transcript
        (RawCtxInterpretedReceive.decodeResponse response).2.key.bytes
        (RawCtxInterpretedReceive.decodeResponse response).2.nonce.bytes
        context.associated_data context.tag 1#u64 context.sender_kid
      .ok (.Ok (.CommitmentRequested
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
          (PqxdhServerAuthBeaconFirstOpening.opening send receive
            (RawCtxInterpretedReceive.decodeResponse response).1
            (RawCtxInterpretedReceive.decodeResponse response).2 context) transcript)))) := by
  rw [BeaconcryptCore.Refinement.RegistrationRecords.beacon_kdf_reply_refines]
  simp only [beaconRecordKdf, record_effects.RecordReceiveKdf.resume, bind_assoc]
  rw [first_receive_resume_exact]
  simp only [bind_tc_ok, record_effects.normalize_receive, first_begin_open, bind_assoc]
  congr 1

/-- Every actual typed first-derivation response reaches the original commitment phase. -/
theorem beacon_record_resume_total (agreement : agreement.BeaconAgreement) (send receive : RatchetChain)
    (context : record.OpenFrameContext) (response : RatchetKdfResponse) :
    ∃ transcript, (beaconRecordKdf agreement send receive context).resume (.Some response) =
      .ok (.Ok (.CommitmentRequested
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
          (PqxdhServerAuthBeaconFirstOpening.opening send receive
            (RawCtxInterpretedReceive.decodeResponse response).1
            (RawCtxInterpretedReceive.decodeResponse response).2 context) transcript))) := by
  obtain ⟨transcript, built⟩ := BeaconcryptCore.PanicFreedom.build_commitment_transcript_ok
    (RawCtxInterpretedReceive.decodeResponse response).2.key.bytes
    (RawCtxInterpretedReceive.decodeResponse response).2.nonce.bytes
    context.associated_data context.tag 1#u64 context.sender_kid
  exact ⟨transcript, by rw [beacon_record_resume, built]; rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_begin_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_begin_open
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_resume_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_resume_total

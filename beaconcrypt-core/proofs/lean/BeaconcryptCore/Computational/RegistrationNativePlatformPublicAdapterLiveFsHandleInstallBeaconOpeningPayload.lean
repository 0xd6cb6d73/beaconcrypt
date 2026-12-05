-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconPreparation
import BeaconcryptCore.Computational.PqxdhServerAuthBeaconFirstOpening
import BeaconcryptCore.PanicFreedom.Pqxdh
/-! The exact first-receive Future constructor keeps old and next opaque chains distinct when replacing the public template payload. Control, empty slots and original frame context remain unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- The actual first-opening payload replacement preserves the exact uncached sequence-one constructor and its original context. -/
theorem first_opening_payload (agreement : agreement.BeaconAgreement)
    (dummySend dummyReceive dummyNext : RatchetChain) (dummyMaterial : RatchetMaterial)
    (context : record.OpenFrameContext) (transcript : commitment.CommitmentTranscript)
    (first second : ChainH) (advanced : KernelH) (material : RatchetMaterial) :
    firstOpeningPendingH
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
        (PqxdhServerAuthBeaconFirstOpening.opening dummySend dummyReceive dummyNext dummyMaterial context) transcript)
      first second advanced material =
      PqxdhServerAuthBeaconFirstOpening.opening second first advanced.receive_chain material context := by
  rfl

/-- Separate send and receive interpretations preserve the exact first-opening control, old and next chains, material and public context. -/
theorem first_opening_map {Send Receive : Type} (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (sending : Send) (old next : Receive) (material : RatchetMaterial) (context : record.OpenFrameContext) :
    RawCtxChainInterpretation.mapOpeningChains send receive
      (PqxdhServerAuthBeaconFirstOpening.opening sending old next material context) =
      PqxdhServerAuthBeaconFirstOpening.opening (send sending) (receive old) (receive next) material context := rfl

/-- The actual transcript builder uses sequence one and exactly the reached cell material and original frame fields. -/
theorem first_opening_transcript (send receive next : ChainH) (material : RatchetMaterial) (context : record.OpenFrameContext) :
    openingTranscriptH (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) material =
      commitment.build_commitment_transcript material.key.bytes material.nonce.bytes context.associated_data context.tag
        1#u64 context.sender_kid := by
  simp only [openingTranscriptH, PqxdhServerAuthBeaconFirstOpening.opening,
    RawCtxInterpretedOpening.sequence, PqxdhServerAuthBeaconFirstOpening.targetPending, bind_tc_ok]

/-- Native first receive admits exactly one KDF request from its source zero-counter and empty-slot initializer. -/
theorem first_receive_begin {Send Receive Context : Type}
    (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (sending : Send) (receiving : Receive) (context : Context) :
    RawCtxOwnerOracle.begin
      ⟨RawCtxChainInterpretation.mapChains send receive
        (PqxdhServerAuthBeaconFirstOpening.initial sending receiving)⟩ 1#u64 context =
      .ReceiveKdfRequested (RawCtxInterpretedReceive.nativeKdf
        (RawCtxChainReceive.nativeKdf send receive
          (PqxdhServerAuthBeaconFirstOpening.requested sending receiving context))) := by
  rw [RawCtxInterpretedReceive.normalBegin_native, RawCtxChainReceive.normalBegin_native,
    PqxdhServerAuthBeaconFirstOpening.begin_one]
  rfl

/-- Every actual typed ratchet response resumes the first receive to the exact uncached Future opening. -/
theorem first_receive_resume {Context : Type} (send receive : RatchetChain) (context : Context)
    (response : RatchetKdfResponse) :
    RawCtxOwnerOracle.resume
      (RawCtxInterpretedReceive.nativeKdf (RawCtxChainReceive.nativeKdf id id
        (PqxdhServerAuthBeaconFirstOpening.requested send receive context))) response =
      .ReceiveOpenRequested (RawCtxInterpretedOpening.toNative
        (PqxdhServerAuthBeaconFirstOpening.opening send receive
          (RawCtxInterpretedReceive.decodeResponse response).1 (RawCtxInterpretedReceive.decodeResponse response).2 context)) := by
  rw [RawCtxInterpretedReceive.normalResume_native]
  have compared := RawCtxChainReceive.normalResume_native id id
    (PqxdhServerAuthBeaconFirstOpening.requested send receive context) (RawCtxInterpretedReceive.decodeResponse response)
  simp only [id_eq, Prod.mk.eta] at compared
  rw [compared, PqxdhServerAuthBeaconFirstOpening.resume_one]
  rfl

/-- The actual fixed-field transcript builder succeeds for every first-opening material and retained frame context. -/
theorem first_opening_transcript_total (send receive next : ChainH) (material : RatchetMaterial) (context : record.OpenFrameContext) :
    ∃ transcript, openingTranscriptH (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) material = .ok transcript := by
  rw [first_opening_transcript]
  exact BeaconcryptCore.PanicFreedom.build_commitment_transcript_ok material.key.bytes material.nonce.bytes
    context.associated_data context.tag 1#u64 context.sender_kid

/-- The literal extracted first receive returns exactly the source KDF object, with no premature opening branch. -/
theorem first_receive_begin_exact {Send Receive Context : Type}
    (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (sending : Send) (receiving : Receive) (context : Context) :
    ratchet.concrete.begin_receive
      ⟨RawCtxChainInterpretation.mapChains send receive
        (PqxdhServerAuthBeaconFirstOpening.initial sending receiving)⟩ 1#u64 context =
      .ok (.ReceiveKdfRequested (RawCtxInterpretedReceive.nativeKdf
        (RawCtxChainReceive.nativeKdf send receive
          (PqxdhServerAuthBeaconFirstOpening.requested sending receiving context)))) :=
  (RawCtxOwnerOracle.begin_exact _ _ _).trans (congrArg RustM.ok
    (first_receive_begin send receive sending receiving context))

/-- The literal extracted first derivation resumes to the exact uncached source opening on every typed response. -/
theorem first_receive_resume_exact {Context : Type} (send receive : RatchetChain) (context : Context)
    (response : RatchetKdfResponse) :
    (RawCtxInterpretedReceive.nativeKdf (RawCtxChainReceive.nativeKdf id id
      (PqxdhServerAuthBeaconFirstOpening.requested send receive context))).resume response =
      .ok (.ReceiveOpenRequested (RawCtxInterpretedOpening.toNative
        (PqxdhServerAuthBeaconFirstOpening.opening send receive
          (RawCtxInterpretedReceive.decodeResponse response).1 (RawCtxInterpretedReceive.decodeResponse response).2 context))) :=
  (RawCtxOwnerOracle.resume_exact _ _).trans (congrArg RustM.ok (first_receive_resume send receive context response))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_payload

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_transcript

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_begin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_resume

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_transcript_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_opening_transcript_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_begin_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_begin_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_resume_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.first_receive_resume_exact

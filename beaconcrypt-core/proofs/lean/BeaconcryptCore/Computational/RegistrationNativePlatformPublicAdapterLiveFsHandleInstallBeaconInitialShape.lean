-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningPayload
import BeaconcryptCore.Computational.RegistrationNativeInitializerFields
import BeaconcryptCore.Refinement.RegistrationRecords
/-! Actual registration initialization reaches the exact empty first-receive kernel and retains the original public frame context. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

def beaconInitial (agreement : agreement.BeaconAgreement) : registration.BeaconInitialKdf :=
  ⟨agreement, PqxdhInitialRatchetComplementarity.beaconPending agreement.root.bytes⟩

theorem beacon_initial_begin (agreement : agreement.BeaconAgreement) :
    registration.begin_beacon_completion agreement = .ok (beaconInitial agreement) := by
  simp only [registration.begin_beacon_completion, RatchetChain.as_bytes, bind_tc_ok,
    RegistrationNativeInitializerFields.beacon_start]
  rfl

theorem beacon_initial_request (agreement : agreement.BeaconAgreement) :
    (beaconInitial agreement).request = .ok ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩ := rfl

theorem initial_kernel_shape (pending : pqxdh.concrete.InitialRatchetKdfPending)
    (response : pqxdh.concrete.InitialRatchetKdfResponse) :
    ∃ send receive : RatchetChain, pqxdh.concrete.resume_initial_ratchet_kdf pending response =
      .ok ⟨PqxdhServerAuthBeaconFirstOpening.initial send receive⟩ := by
  obtain ⟨chains, split⟩ := BeaconcryptCore.PanicFreedom.split_initial_ratchet_kdf_output_ok
    response.bytes pending.initialization
  refine ⟨chains.send_chain, chains.receive_chain, ?_⟩
  simp only [pqxdh.concrete.resume_initial_ratchet_kdf,
    pqxdh.concrete.InitialRatchetKdfResponse.as_bytes, bind_tc_ok, split,
    pqxdh.InitialRatchetChains.into_parts]
  rfl

def beaconRecordKdf (agreement : agreement.BeaconAgreement) (send receive : RatchetChain)
    (context : record.OpenFrameContext) : registration.BeaconRecordKdf :=
  ⟨agreement, ⟨RawCtxInterpretedReceive.nativeKdf (RawCtxChainReceive.nativeKdf id id
    (PqxdhServerAuthBeaconFirstOpening.requested send receive context))⟩⟩

theorem beacon_record_request (agreement : agreement.BeaconAgreement) (send receive : RatchetChain)
    (context : record.OpenFrameContext) :
    (beaconRecordKdf agreement send receive context).request = .ok (RawCtxChainSend.nativeRequest receive) := rfl

theorem beacon_initial_resume (agreement : agreement.BeaconAgreement)
    (response : pqxdh.concrete.InitialRatchetKdfResponse) :
    ∃ send receive : RatchetChain, (beaconInitial agreement).resume (.Some response) = (do
      let parsed ← record.OpenFrameContext.from_frame agreement.application_ciphertext
        agreement.binding.associated_data agreement.candidate.server_binding.identity_key_id
      match parsed with
      | .None => do
        let aborted ← pqxdh.beacon_abort_candidate agreement.candidate
        .ok (.Err aborted)
      | .Some context => .ok (.Ok (.KdfRequested (beaconRecordKdf agreement send receive context)))) := by
  obtain ⟨send, receive, kernel⟩ := initial_kernel_shape (beaconInitial agreement).pending response
  refine ⟨send, receive, ?_⟩
  rw [BeaconcryptCore.Refinement.RegistrationRecords.beacon_initial_request_refines, kernel]
  simp only [bind_tc_ok, record_effects.begin_record_receive, bind_assoc]
  congr 1
  funext parsed
  cases parsed with
  | none => rfl
  | some context =>
    simp only [bind_assoc]
    change (do
      let effect ← ratchet.concrete.begin_receive
        ⟨RawCtxChainInterpretation.mapChains id id (PqxdhServerAuthBeaconFirstOpening.initial send receive)⟩
        1#u64 context
      let received ← record_effects.normalize_receive effect
      registration.normalize_beacon_open agreement received) = _
    rw [first_receive_begin_exact]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconInitial
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_begin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.initial_kernel_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.initial_kernel_shape
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconRecordKdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconRecordKdf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_record_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_resume

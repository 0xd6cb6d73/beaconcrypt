-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix
/-! The complete literal first-record AEAD/hash/raw-writer source suffix succeeds for the control application's derived prefixed context. All callbacks retain their actual reached World/platform state; no completed record or callback success is a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame erased)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix (Local)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response : Type}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "write" => RegistrationNativePlatformSourceBuild.write (RegistrationNativePlatformConcreteSource.helper reserveFrame)

/-- Actual full source AEAD, mutable commitment hash, raw allocation and continuation return the same successfully advanced record. -/
theorem from_aead (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerRecordAead) (header : Std.Array U8 8#usize)
    (one : pending.state.application.val.length = 1)
    (context : pending.pending.seal.context.plaintext = pending.state.application)
    (prefixed : pending.pending.seal.context.prefix = .Some header)
    (raw : pending.pending.seal.context.encoding = .Raw)
    (before : Local (n := n)) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × Local (n := n)) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec keyView () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ completed, result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val.length = 89 := by
  have request : pending.request = .ok ⟨pending.pending.seal.material.key.bytes,
      pending.pending.seal.material.nonce.bytes, pending.pending.seal.context.associated_data,
      .Prefixed header pending.state.application⟩ := by
    simp only [registration.ServerRecordAead.request, record_effects.SealAead.request,
      ratchet.concrete.SendSeal.impl.material, ratchet.concrete.SendSeal.impl.context,
      ratchet.RatchetMaterial.impl.key, ratchet.RatchetMaterial.impl.nonce,
      ratchet.RatchetKey.as_bytes, ratchet.RatchetNonce.as_bytes,
      record_effects.SealFrameContext.plaintext_request, bind_tc_ok, context, prefixed]
  simp only [RegistrationNativePlatformSourceRecord.fromAeadWithHash, request,
    RegistrationNativePlatformServerRecord.continueWith, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨sealed, called, continued⟩ := supported
  have returned := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.source_prefixed hmac codec
    pending.pending.seal.material.key.bytes pending.pending.seal.material.nonce.bytes
    pending.pending.seal.context.associated_data header pending.state.application one before previous sealed called
  rw [returned] at continued
  obtain ⟨next, resumed, state, sealSame, body, _tag, _transcript⟩ :=
    RegistrationRecords.server_aead_reply_refines pending
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined header pending.state.application one)
      (Std.Array.repeat 16#usize 0#u8)
  simp only [bind_tc_ok, resumed, RegistrationNativePlatformServerRecord.continueResult] at continued
  obtain ⟨completed, completedReply, candidate, binding, kernel, length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.from_commitment hmac codec next
      (by simpa only [state] using one)
      (by rw [body]; simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined,
        List.length_append, header.property, one]; rfl)
      (by simpa only [sealSame] using raw) sealed.1.2 sealed.2 result continued
  exact ⟨completed, completedReply, by simpa only [state] using candidate,
    by simpa only [state] using binding, by simpa only [sealSame] using kernel, length⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead.from_aead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordAead.from_aead

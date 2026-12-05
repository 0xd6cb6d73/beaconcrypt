-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
/-! The original root candidate and the literally retained token preserve the same registration identifier, binding, ephemeral public key and KEM ciphertext. Only the original root preimage is cleared. These functional field receipts do not disclose private original root inputs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields
open BeaconcryptCore.Refinement

/-- Actual successful root resumption preserves every pending registration field while clearing only its root input. -/
theorem resumed (pending : agreement.RootKdfPending)
    (reply : core.option.Option (Array U8 32#usize)) (completed : agreement.ServerAgreement)
    (actual : pending.resume reply = .ok (.ServerComplete completed)) :
    ∃ original binding, pending.candidate = .Server original binding ∧
      completed.pending = { original with root_key_input := ⟨Std.Array.repeat 192#usize 0#u8⟩ } ∧ completed.binding = binding := by
  cases reply with
  | none =>
    rw [KeyAgreement.root_failure_refines] at actual
    cases candidateEq : pending.candidate <;> simp only [candidateEq] at actual <;>
      cases RustM.ok.inj actual
  | some root =>
    rw [KeyAgreement.root_success_refines] at actual
    cases candidateEq : pending.candidate with
    | Server candidate binding =>
      simp only [candidateEq] at actual
      cases RustM.ok.inj actual
      exact ⟨candidate, binding, rfl, rfl, rfl⟩
    | Beacon candidate binding ciphertext =>
      simp only [candidateEq] at actual
      cases RustM.ok.inj actual

/-- The retained same-source token's registration identifier and public agreement fields are those of the actual original private root request. -/
theorem receipt {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
    (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (completed : agreement.ServerAgreement)
    (trace : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace
      (RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterArchivalRootService.State))
    (recorded : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt hkdf hmac completed trace) :
    ∃ original binding, recorded.pending.candidate = .Server original binding ∧
      recorded.root.request.input = original.root_key_input.bytes ∧
      original.registration_id = completed.pending.registration_id ∧
      original.server_binding = completed.pending.server_binding ∧
      original.beacon_identity_public_key = completed.pending.beacon_identity_public_key ∧
      original.ephemeral_public_key = completed.pending.ephemeral_public_key ∧
      original.kem_ciphertext = completed.pending.kem_ciphertext ∧ binding = completed.binding := by
  obtain ⟨original, binding, candidateEq, same, bindingEq⟩ := resumed recorded.pending recorded.root.reply completed recorded.resumed
  obtain ⟨request, requested, input, _info⟩ := KeyAgreement.root_request_refines recorded.pending
  have equal : request = recorded.root.request := by simpa only [requested, RustM.ok.injEq] using recorded.requested
  subst request
  rw [candidateEq] at input
  exact ⟨original, binding, candidateEq, input, by rw [same], by rw [same], by rw [same], by rw [same], by rw [same], bindingEq.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields.resumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields.resumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields.receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceiptFields.receipt

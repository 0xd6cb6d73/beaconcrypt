-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlStepQuery
/-! The literal non-root Word phases expose exactly one original agreement query after their original getter succeeds. Optional failures and the symbolic KEM Word are retained in each complete continuation; these are local AST equations for the actual bounded driver. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- The literal encapsulation phase retains both optional branches and the actual returned symbolic Word. -/
theorem word_encapsulate_step (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (request : core.option.Option (Array U8 1184#usize))
    (getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.EncapsulationPending).public_key = .ok request) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Encapsulate ⟨state⟩, word⟩ =
      (fun reply => match reply with
        | .None => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.EncapsulationPending).resume .None)
        | .Some (ciphertext, shared) => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance shared
            ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.EncapsulationPending).resume (.Some (ciphertext, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.encapsulate request, word) : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.encapsulate request, word))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, getter, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  rw [map_eq_bind_pure_comp]
  congr 1
  funext reply
  cases reply <;> rfl

/-- The literal public conversion phase uses its original getter and exact resume. -/
theorem word_public_step (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (request : Array U8 32#usize)
    (getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.PublicConversionPending).public_key = .ok request) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.ConvertPublic ⟨state⟩, word⟩ =
      (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.PublicConversionPending).resume reply)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.convertPublic request, word) : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.convertPublic request, word))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, getter, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, bind_pure_comp]
  rfl

/-- The literal identity conversion phase retains the original Boolean resume. -/
theorem word_secret_step (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.ConvertSecret ⟨state⟩, word⟩ =
      (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.SecretConversionPending).resume reply)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.convertSecret .LocalIdentity, word) : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.convertSecret .LocalIdentity, word))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, (KeyAgreement.conversion_kem_requests_refine (RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)).2.2.2.1,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, bind_pure_comp]
  rfl

/-- The literal DH phase retains its original position, getter and optional reply. -/
theorem word_dh_step (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (position : agreement.DhPosition) (request : agreement.DhRequest)
    (getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, position⟩ : agreement.DhPending).request = .ok request) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Dh ⟨state, position⟩, word⟩ =
      (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, position⟩ : agreement.DhPending).resume reply)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.dh request, word) : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.dh request, word))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, getter, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, bind_pure_comp]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_encapsulate_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_encapsulate_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_public_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_public_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_secret_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_secret_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_dh_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_dh_step

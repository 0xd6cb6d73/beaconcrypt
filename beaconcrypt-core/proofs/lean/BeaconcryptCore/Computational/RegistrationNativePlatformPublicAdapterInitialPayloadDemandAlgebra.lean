-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandExposure
/-! Two actual Server material demands at the same protected full input expose a candidate-equal literal once their one-use atom credit is discharged. The argument applies at the demand cut and requires no later successful record or installation. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra
open PqxdhJointIdentity (Primitives IdentitySeed DhOutput)
open PqxdhJointGapDh (DhInterface ScalarBytes)
open PqxdhKemIndCca (MlKemSharedSecret)
open RegistrationNativeSecretWord (Word Key)
open RegistrationNativeSecretWordMessage (Message input eval)

def atomCount (messages : List Message) : Nat := messages.countP fun message => decide (message.kem = .atom)

/-- Full-input aliases preserve the exact native prefix and suffix; two same-input demands cannot both use the one opaque Server atom. -/
theorem repeat_literal (joint : Primitives) (dh : DhInterface joint) (seed : IdentitySeed) (scalar : ScalarBytes)
    (candidate : MlKemSharedSecret) (target : Option DhOutput) (messages : List Message)
    (bounded : atomCount messages ≤ 1) (earlier middle later : List Message) (first second : Message)
    (bytes : Pqxdh.Bytes) (shape : messages = earlier ++ [first] ++ middle ++ [second] ++ later)
    (firstInput : RegistrationNativeRelatedFamily.input joint dh seed scalar (eval candidate first) = some bytes)
    (secondInput : RegistrationNativeRelatedFamily.input joint dh seed scalar (eval candidate second) = some bytes)
    (selected : RegistrationNativeSelectiveHiddenService.selected (RegistrationNativeKeyFamilyPreparation.inside target) candidate bytes = true) :
    ∃ message key, message ∈ messages ∧ input joint dh seed scalar message = some key ∧
      RegistrationNativeSecretWordProtection.inside target key.head = true ∧ key.word = .literal candidate := by
  obtain ⟨firstKey, firstFormed, firstWord, firstValue, firstInside⟩ :=
    RegistrationNativeSecretWordAtomRepeatLiteral.selected_input joint dh seed scalar candidate target first bytes firstInput selected
  obtain ⟨secondKey, secondFormed, secondWord, secondValue, secondInside⟩ :=
    RegistrationNativeSecretWordAtomRepeatLiteral.selected_input joint dh seed scalar candidate target second bytes secondInput selected
  cases firstShape : first.kem with
  | literal value =>
    have same : value = candidate := by simpa only [firstWord, firstShape, Word.eval] using firstValue
    subst value
    exact ⟨first, firstKey, by rw [shape]; simp, firstFormed, firstInside, firstWord.trans firstShape⟩
  | atom =>
    cases secondShape : second.kem with
    | literal value =>
      have same : value = candidate := by simpa only [secondWord, secondShape, Word.eval] using secondValue
      subst value
      exact ⟨second, secondKey, by rw [shape]; simp, secondFormed, secondInside, secondWord.trans secondShape⟩
    | atom =>
      simp only [atomCount, shape, List.countP_append, List.countP_singleton, firstShape, secondShape,
        decide_true, ite_true] at bounded
      omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra.repeat_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra.repeat_literal

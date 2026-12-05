-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat
/-! Actual repeated native Server-demand positions pull back to the same actual symbolic callback-block positions under literal message evaluation. No message, KEM or handle injectivity is needed. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeatEvaluation
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure (serverLog)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (DemandRepeated)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (WordBlock NativeBlock evaluate)

private theorem serverLog_map {X Y : Type} (observe : X → Y)
    (blocks : List (RegistrationNativeRawAdapter.TypedSpec.Domain × List X)) :
    serverLog (blocks.map (fun block => (block.1,block.2.map observe))) = (serverLog blocks).map observe := by
  simp only [serverLog, List.map_map, List.map_flatten]
  congr 1
  apply List.map_congr_left
  rintro ⟨tag,entries⟩ _
  rcases tag with coin | command
  all_goals first | (cases command <;> rfl) | rfl
private theorem repeated_map {X : Type} (observe : X → RegistrationNativeRelatedFamily.Message)
    (inputOf : RegistrationNativeRelatedFamily.Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (entries : List X)
    (repeated : DemandRepeated inputOf inside candidate (entries.map observe)) :
    ∃ earlier middle later first second bytes,
      entries = earlier ++ first :: (middle ++ second :: later) ∧
      inputOf (observe first) = some bytes ∧ inputOf (observe second) = some bytes ∧
      RegistrationNativeSelectiveHiddenService.selected inside candidate bytes = true := by
  obtain ⟨earlier,middle,later,first,second,bytes,split,firstInput,secondInput,selected⟩ := repeated
  obtain ⟨pre,tail,entriesEq,_preEq,tailEq⟩ := List.map_eq_append_iff.mp split
  obtain ⟨firstWord,rest,tailEq',firstEq,restEq⟩ := List.map_eq_cons_iff.mp tailEq
  obtain ⟨mid,tailSecond,restEq',_midEq,tailSecondEq⟩ := List.map_eq_append_iff.mp restEq
  obtain ⟨secondWord,post,tailSecondEq',secondEq,_⟩ := List.map_eq_cons_iff.mp tailSecondEq
  refine ⟨pre,mid,post,firstWord,secondWord,bytes,?_,
    (congrArg inputOf firstEq).trans firstInput,(congrArg inputOf secondEq).trans secondInput,selected⟩
  rw [entriesEq,tailEq',restEq',tailSecondEq']

variable {ι KemSK A Platform : Type} {base : OracleSpec ι}
/-- Two actual repeated native Server-demand positions evaluate from two positions in the same Word callback blocks, without any injectivity assumption. -/
theorem repeated_word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.WordResult source A Platform)
    (repeated : DemandRepeated (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
      (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))) candidate
      (serverLog (evaluate candidate result.2).2)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.Repeated setup source seed scalar candidate result := by
  have symbolic := repeated_map (RegistrationNativeSecretWordMessage.eval candidate)
    (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
    (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))) candidate
    (serverLog result.2.2) (by simpa only [evaluate,serverLog_map] using repeated)
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.Repeated,
    List.cons_append,List.nil_append,List.append_assoc] using symbolic

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeatEvaluation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeatEvaluation.repeated_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeatEvaluation.repeated_word

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut
/-! The actual candidate-free Word Beacon step first creates its completed agreement only from root resumption. The original extracted step relation discharges this source-support fact without root inversion or a supplied successful execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPredecessor
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
private theorem observe_beacon (result : RustM agreement.AgreementEffect × RegistrationNativeSecretWord.Word)
    (completed : agreement.BeaconAgreement) (word : RegistrationNativeSecretWord.Word)
    (same : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe result = .ok (.BeaconComplete completed, word)) :
    result.1 = .ok (.BeaconComplete completed) := by
  rcases result with ⟨result, retained⟩
  cases result with
  | fail error | div => cases same
  | ok phase =>
    have fields : (phase, retained) = (.BeaconComplete completed, word) := RustM.ok.inj same
    exact congrArg (fun value => RustM.ok value.1) fields

/-- A successful candidate-free agreement step can first create Beacon completion only from its literal root phase. The source predecessor theorem is applied through the actual local Word realization, not a caller phase equation. -/
theorem word_predecessor (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (initial final : Frame) (completed : agreement.BeaconAgreement)
    (finished : final.skeleton = .BeaconComplete completed)
    (supported : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)) :
    (∃ pending, initial.skeleton = .RootKdf pending) ∨ initial.skeleton = .BeaconComplete completed := by
  have mapped : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate (.ok final) ∈
      support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate <$>
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ supported
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step_realize] at mapped
  obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ mapped
  have phase : actual.1 = .ok (.BeaconComplete completed) := by
    apply observe_beacon actual completed final.word
    have same' : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe actual =
        .ok (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate final, final.word) := same.symm
    have evaluated : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate final =
        .BeaconComplete completed := by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate, finished,
        RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase]
    exact same'.trans (congrArg RustM.ok (congrArg (fun value => (value, final.word)) evaluated))

  have original : .ok (.BeaconComplete completed) ∈ support
      (RegistrationAgreementExecutor.step (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate initial)) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate) _ initial.word
    rw [StateT.run'_eq, support_map]
    exact ⟨actual, called, phase⟩
  have edge := RegistrationAgreementExecutor.step_sound _ _ original
  rcases RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.predecessor completed edge with root | terminal
  · obtain ⟨pending, same⟩ := root
    rcases initial with ⟨skeleton, word⟩
    cases skeleton <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate,
        RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase] at same
    all_goals first | exact Or.inl ⟨_, rfl⟩ | cases same
  · rcases initial with ⟨skeleton, word⟩
    cases skeleton <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate,
        RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase] at terminal
    all_goals first | exact Or.inr terminal | cases terminal

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPredecessor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPredecessor.word_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPredecessor.word_predecessor

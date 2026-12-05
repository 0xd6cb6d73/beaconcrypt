-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishPredecessor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishTail
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! Every actual successful Beacon agreement contains a same-run successful root read carrying its final Word. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed

open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState Auxiliary
local notation "Combined" => Env × ModelState
local notation "Read" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK
local notation "implementation" => modelAgreement setup ambient selected pairs publicKey challenge candidate root exposed

private def Covered (past : List Read) (frame : Frame) (current : Combined) : Prop :=
  past <+: current.2.1.2.2 ∧ ∀ completed, frame.skeleton = .BeaconComplete completed →
    ∃ read ∈ current.2.1.2.2.drop past.length, read.word = frame.word ∧ read.reply = .Some completed.root.bytes

private theorem step_covered (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (past : List Read) (initial final : Frame) (before after : Combined)
    (prior : Covered past initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (implementation owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial)).run before)) :
    Covered past final after := by
  have historyPrefix : before.2.1.2.2 <+: after.2.1.2.2 := by
    exact OracleComp.simulateQ_run_preserves_inv_of_query (implementation owner oneTime)
      (fun state => before.2.1.2.2 <+: state.2.1.2.2)
      (fun query state kept reached called => kept.trans
        (model_agreement_prefix setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime query state reached.2 reached.1 called))
      _ before (List.prefix_refl _) ((.ok final : RustM Frame), after) supported
  refine ⟨prior.1.trans historyPrefix, ?_⟩
  intro completed finished
  have localSupport : .ok final ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step initial) := by
    apply OracleComp.support_simulateQ_run'_subset (implementation owner oneTime) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨(.ok final, after), supported, rfl⟩
  rcases word_predecessor candidate initial final completed finished localSupport with rootPhase | terminal
  · obtain ⟨pending, phase⟩ := rootPhase
    rcases initial with ⟨skeleton, word⟩
    dsimp only at phase
    subst skeleton
    obtain ⟨request, reply, middle, requested, called, same, replyEq, wordEq⟩ :=
      beacon_root_step (implementation owner oneTime) pending word final completed before after supported finished
    have fixed := RegistrationNativePlatformPublicAdapterArchivalRootService.pending_fixed
      (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) request requested
    obtain ⟨read, history, _original, readWord, readReply⟩ :=
      model_agreement_root setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime request word fixed before middle reply called
    subst after
    refine ⟨read, ?_, readWord.trans wordEq.symm, readReply.trans replyEq⟩
    rw [history, List.drop_append_of_le_length prior.1.length_le]
    simp
  · rcases initial with ⟨skeleton, word⟩
    dsimp only at terminal
    subst skeleton
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior.2 completed rfl

private theorem drive_covered (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (past : List Read) (fuel : Nat) (initial final : Frame) (before after : Combined)
    (prior : Covered past initial before)
    (supported : (.ok final, after) ∈ support ((simulateQ (implementation owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel initial)).run before)) :
    Covered past final after := by
  induction fuel generalizing initial final before after with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | succ fuel ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, simulateQ_bind,
      StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
    cases result with
    | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at continued
      cases continued.1
    | ok next => exact ih next final middle after (step_covered setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime past initial next before middle prior called) continued

theorem driver_read (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : agreement.PublicConversionPending) (marker : Word) (fuel : Nat) (final : Frame) (completed : agreement.BeaconAgreement)
    (environment finalEnv : Env) (before after : ModelState) (finished : final.skeleton = .BeaconComplete completed)
    (supported : ((.ok final, finalEnv), after) ∈ support ((simulateQ modelService
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel ⟨.ConvertPublic pending, marker⟩)).run environment)).run before)) :
    ∃ read ∈ after.1.2.2.drop before.1.2.2.length, read.word = final.word ∧ read.reply = .Some completed.root.bytes := by
  have joint : (.ok final, (finalEnv, after)) ∈ support ((simulateQ (implementation owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel ⟨.ConvertPublic pending, marker⟩)).run (environment, before)) := by
    rw [model_agreement_program]
    rw [support_map]
    exact Set.mem_image_of_mem _ supported
  have prior : Covered before.1.2.2 ⟨.ConvertPublic pending, marker⟩ (environment, before) := by
    refine ⟨List.prefix_refl _, ?_⟩
    intro completed impossible
    cases impossible
  exact (drive_covered setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime before.1.2.2 fuel _ final (environment, before) (finalEnv, after) prior joint).2 completed finished

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.driver_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.driver_read

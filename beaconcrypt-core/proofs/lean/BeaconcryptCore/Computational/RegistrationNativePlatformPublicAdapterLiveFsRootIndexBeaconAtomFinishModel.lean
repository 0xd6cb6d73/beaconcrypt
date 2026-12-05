-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishTail
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! The logged agreement and arbitrary-root model compose on their complete joint state; every callback preserves earlier root reads. -/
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

local notation "Env" => RegistrationWorldAgreementCompiler.EnvState Auxiliary
local notation "Combined" => Env × ModelState

noncomputable def modelAgreement (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec (StateT Combined ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ modelService ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime query).run before.1)).run before.2

theorem model_agreement_program (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    {Value : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (environment : Env) (before : ModelState) :
    (simulateQ (modelAgreement setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime) work).run (environment, before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ modelService ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime) work).run environment)).run before := by
  induction work using OracleComp.inductionOn generalizing environment before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    simp only [StateT.run, modelAgreement, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1.1 result.1.2 result.2

theorem model_program_prefix {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before after : ModelState) (reply : Value)
    (called : (reply, after) ∈ support ((simulateQ modelService work).run before)) :
    before.1.2.2 <+: after.1.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query modelService
    (fun state => before.1.2.2 <+: state.1.2.2)
    (fun query state prior reached supported => prior.trans (by
      rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history
        setup ambient selected pairs publicKey challenge candidate exposed root query state reached supported]
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance_prefix _ _ _ _))
    work before (List.prefix_refl _) (reply, after) called

theorem model_agreement_prefix (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) (before after : Combined)
    (reply : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query)
    (called : (reply, after) ∈ support ((modelAgreement setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime query).run before)) :
    before.2.1.2.2 <+: after.2.1.2.2 := by
  simp only [modelAgreement, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, reached, same⟩ := called
  cases same
  exact model_program_prefix setup ambient selected pairs publicKey challenge candidate root exposed _ before.2 actual.2 actual.1 reached

theorem model_agreement_root (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (request : agreement.RootKdfRequest) (word : Word)
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request)
    (before after : Combined) (reply : RegistrationNativePlatformPublicAdapterArchivalRootService.Spec.Range request)
    (called : (reply, after) ∈ support ((modelAgreement setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime (.root request, word)).run before)) :
    ∃ read, after.2.1.2.2 = before.2.1.2.2 ++ [read] ∧ read.original = request ∧ read.word = word ∧ read.reply = reply := by
  simp only [modelAgreement, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, reached, same⟩ := called
  change actual ∈ support ((simulateQ modelService
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime (.root request, word)).run before.1)).run before.2) at reached
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    StateT.run_map] at reached
  obtain ⟨rootResult, supported, rootSame⟩ := mem_support_map_peel _ _ reached
  cases rootSame
  cases same
  have history := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history
    setup ambient selected pairs publicKey challenge candidate exposed root (.inr (.inl (.inr (request, word)))) before.2 rootResult supported
  refine ⟨⟨(before.2.1.1, before.2.1.2.1), request, word, rootResult.1⟩, ?_, rfl, rfl, rfl⟩
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, ite_true] using history

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.modelAgreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.modelAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_agreement_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_agreement_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_agreement_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_agreement_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_agreement_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_agreement_root

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordAcceptCounter
/-! Ordinary and non-Accept callbacks frame the selected first-getter phase even when private roots and their cache are arbitrary. These are source facts about the complete callback, not real-root transport hypotheses. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK E P Cache Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)


variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
local notation "ModelState" => WordState × Cache
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup ambient selected pairs publicKey challenge candidate root

/-- Arbitrary private root replies and cache effects retain the exact ordinary-mode getter phase. -/
theorem ordinary_model_query_phase (query : (WordSpec).Domain) (before : ModelState)
    (result : (WordSpec).Range query × ModelState)
    (called : result ∈ support ((modelService false query).run before)) :
    result.2.1.2.1.2 = before.1.2.1.2 := by
  rcases query with ambientQuery | ((primitive | request) | publicQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    StateT.run, support_map] at called
  all_goals rcases called with ⟨actual, sampled, rfl⟩
  all_goals first | rfl | exact ordinary_query_phase setup ambient selected pairs publicKey challenge candidate _ before.1 actual sampled

/-- Every adaptive ordinary-mode source program frames the phase under arbitrary roots and their complete private cache state. -/
theorem ordinary_model_program_phase (work : OracleComp WordSpec Value) (before : ModelState)
    (result : Value × ModelState)
    (called : result ∈ support ((simulateQ (modelService false) work).run before)) :
    result.2.1.2.1.2 = before.1.2.1.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (modelService false)
    (fun current => current.1.2.1.2 = before.1.2.1.2)
    (fun query current prior result supported =>
      (ordinary_model_query_phase setup ambient selected pairs publicKey challenge candidate root query current result supported).trans prior)
    work before rfl result called

/-- The actual private-root source modes differ only at the exposed encapsulation getter. -/
theorem nonGetter_model_mode (exposed : Bool) (query : (WordSpec).Domain)
    (absent : ¬ RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter (KemSK := KemSK) query) :
    modelService exposed query = modelService false query := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  all_goals first | rfl | exact False.elim (absent True.intro)

/-- Every actual non-Accept callback frames the phase in either exposure mode, including its private root replies and cache effects. -/
theorem nonAccept_model_phase (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept query)
    (before : ModelState) (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ModelState)
    (called : result ∈ support ((simulateQ (modelService exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before)) :
    result.2.1.2.1.2 = before.1.2.1.2 :=
  ordinary_model_program_phase setup ambient selected pairs publicKey challenge candidate root _ before result
    ((RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_substitution
      (modelService exposed) (modelService false)
      (nonGetter_model_mode setup ambient selected pairs publicKey challenge candidate root exposed)
      setup checks wire query ordinary) ▸ called)

/-- The actual first matching getter returns the challenge and atom with its entire native/provider/history/cache poststate. -/
theorem first_model_getter (before : ModelState)
    (result : (MlKem768Ciphertext × RegistrationNativeSecretWord.Word) × ModelState)
    (unused : before.1.2.1.2 = none)
    (called : result ∈ support ((modelService true
      (.inr (.inl (.inl (.inr (.inr publicKey)))))).run before)) :
    result = ((challenge, RegistrationNativeSecretWord.Word.atom),
      ((before.1.1, ((before.1.2.1.1, some challenge), before.1.2.2)), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    StateT.run, support_map] at called
  exact let ⟨actual, sampled, same⟩ := called
    same ▸ congrArg (fun value : (MlKem768Ciphertext × RegistrationNativeSecretWord.Word) × WordState =>
      (value.1, (value.2, before.2)))
      (first_mode_getter setup ambient selected pairs publicKey challenge candidate before.1 actual unused sampled)

#guard_full_output_values ordinary_model_query_phase includes [ordinary_query_phase]
#guard_full_output_values ordinary_model_program_phase includes [ordinary_model_query_phase]
#guard_full_output_values nonAccept_model_phase includes [ordinary_model_program_phase, nonGetter_model_mode,
  RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_substitution,
  RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_quiet]
#guard_full_output_values first_model_getter includes [first_mode_getter]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service includes [
  RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
  RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_model_query_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_model_query_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_model_program_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_model_program_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonGetter_model_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonGetter_model_mode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonAccept_model_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonAccept_model_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.first_model_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.first_model_getter

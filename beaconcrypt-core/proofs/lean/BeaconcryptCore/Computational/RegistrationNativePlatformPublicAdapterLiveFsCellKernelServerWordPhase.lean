-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet
/-! The selected getter phase is framed by actual ordinary-mode executions and non-Accept source callbacks. Full native/platform effects are retained; no arbitrary ambient state-purity law is assumed. These source cuts supply the selected-Accept temporal induction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

/-- Every ordinary-mode primitive retains the exact first-use phase, including genuine encapsulation, all pool operations and full native callbacks. -/
theorem ordinary_query_phase (query : (WordSpec).Domain) (before : WordState)
    (result : (WordSpec).Range query × WordState)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup ambient selected pairs publicKey challenge candidate false query).run before)) :
    result.2.2.1.2 = before.2.1.2 := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, Bool.false_eq_true, ite_false, StateT.lift, RegistrationNativeSecretWordKemEarly.early,
    RegistrationNativeSecretWordKemProvider.ordinary, StateT.monad_pure_def, StateT.pure,
    bind_pure_comp, Functor.map_map, map_pure, mem_support_pure_iff] at called
  all_goals first
    | exact congrArg (fun result : _ × WordState => result.2.2.1.2) called
    | exact (let ⟨_actual, _sampled, same⟩ := mem_support_map_peel _ _ called
        congrArg (fun result : _ × WordState => result.2.2.1.2) same)

/-- Arbitrary adaptive ordinary-mode programs frame the exact source getter phase without constraining native or platform callbacks. -/
theorem ordinary_program_phase (work : OracleComp WordSpec Value) (before : WordState)
    (result : Value × WordState)
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup ambient selected pairs publicKey challenge candidate false) work).run before)) :
    result.2.2.1.2 = before.2.1.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate false)
    (fun current => current.2.1.2 = before.2.1.2)
    (fun query current prior result supported =>
      (ordinary_query_phase setup ambient selected pairs publicKey challenge candidate query current result supported).trans prior)
    work before rfl result called

/-- The two actual modes differ only at the exposed encapsulation getter. -/
theorem nonGetter_mode (exposed : Bool) (query : (WordSpec).Domain)
    (absent : ¬ RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter (KemSK := KemSK) query) :
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup ambient selected pairs publicKey challenge candidate exposed query =
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup ambient selected pairs publicKey challenge candidate false query := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  all_goals first | rfl | exact False.elim (absent True.intro)

/-- Every complete actual non-Accept callback, including current constructor/Bundle/Finish and all failures, frames the exact selected getter phase in either exposure mode. The no-getter certificate is derived from its actual source AST. -/
theorem nonAccept_phase (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept query)
    (before : WordState) (result : RegistrationNativeRawAdapter.TypedSpec.Range query × WordState)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before)) :
    result.2.2.1.2 = before.2.1.2 :=
  ordinary_program_phase setup ambient selected pairs publicKey challenge candidate _ before result
    ((RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_substitution
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate false)
      (nonGetter_mode setup ambient selected pairs publicKey challenge candidate exposed)
      setup checks wire query ordinary) ▸ called)

#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic includes [
  RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
  RegistrationNativeSecretWordKemEarly.early, RegistrationNativeSecretWordKemProvider.pool]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic includes [StateT.lift]
#guard_full_output_values ordinary_program_phase includes [ordinary_query_phase]
#guard_full_output_values nonAccept_phase includes [ordinary_program_phase, nonGetter_mode,
  RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_substitution,
  RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_quiet]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_query_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_query_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_program_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.ordinary_program_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonGetter_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonGetter_mode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonAccept_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonAccept_phase

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement
/-! The actual root leaf returns only presence and a symbolic completion to the executable controller. The private source service records the entire real optional reply; exact operational transport retains root refusals as well as both successful roles. This is a source omission construction, not an independence assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Completion request resume interpret record)

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

abbrev Request := agreement.RootKdfPending × Word
abbrev Spec := Request →ₒ Bool

def present : core.option.Option (Array U8 32#usize) → Bool
  | .None => false
  | .Some _ => true

def program (pending : agreement.RootKdfPending) (word : Word) : OracleComp Spec Completion :=
  resume pending word <$> (Spec.query (pending, word) : OracleComp Spec Bool)

def source : QueryImpl Spec
    (StateT Roots (OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec)) := fun selected roots =>
  (fun reply => (present reply, record selected.1 selected.2 reply roots)) <$>
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.root (request selected.1), selected.2) :
      OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec _)

/-- The exact original root leaf and its full private reply cache are reconstructed from the root-free completion on every optional reply, without a caller root/whole-run equation. -/
theorem program_source (pending : agreement.RootKdfPending) (word : Word) (roots : Roots) :
    (fun result => (.ok (interpret result.2 result.1), result.2)) <$>
      (simulateQ source (program pending word)).run roots =
      (fun reply => (pending.resume reply, record pending word reply roots)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.root (request pending), word) :
          OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec _) := by
  simp only [program, simulateQ_map, simulateQ_spec_query, StateT.run, map_apply, source, Functor.map_map, Prod.map_def, id_eq]
  congr 1
  funext reply
  cases reply with
  | none =>
    exact congrArg (fun result => (result, roots))
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_none pending word roots).symm
  | some root =>
    exact congrArg (fun result => (result, record pending word (.Some root) roots))
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_some pending word root roots).symm

def track (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query → Roots → Roots :=
  match query with
  | (.root request, word) => fun reply roots => match reply with
      | .None => roots
      | .Some root => Function.update roots
          (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) root
  | _ => fun _ roots => roots

def actual : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
    (StateT Roots (OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec)) := fun query roots =>
  (fun reply => (reply, track query reply roots)) <$>
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query query :
      OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec _)

/-- The source-tracked actual Word agreement root step equals the executable root-reference leaf, including the exact pre-clear descriptor, both complete roles, rejection and private service poststate. -/
theorem word_step_source (original : agreement.RootKdfPending) (word : Word) (roots : Roots) :
    (fun result => (.ok (⟨interpret result.2 result.1, word⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), result.2)) <$>
      (simulateQ source (program (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) word)).run roots =
      (simulateQ actual (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step
        ⟨.RootKdf original, word⟩)).run roots := by
  have coupled := congrArg (fun computation => (fun result =>
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word result.1, result.2)) <$> computation)
      (program_source (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) word roots)
  simp only [Functor.map_map] at coupled
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    RegistrationNativePlatformPublicAdapterArchivalRootReference.requested,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith,
    simulateQ_map, simulateQ_spec_query, actual, StateT.run, map_apply, bind_pure_comp,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance,
    Functor.map_map, Prod.map_def, id_eq, RawCtxMaterialInterpretation.rust_map_ok, record, track,
    RegistrationNativePlatformPublicAdapterArchivalRootReference.key] at coupled ⊢
  convert coupled using 1
  congr 1
  funext reply
  cases reply <;> rfl

/-- Root-reference construction asks the original root service once; no output draw or native callback is added. -/
theorem program_bound (pending : agreement.RootKdfPending) (word : Word) :
    (program pending word).IsTotalQueryBound 1 := by
  simp only [program, IsTotalQueryBound, isQueryBound_map_iff, isQueryBound_query_iff]
  trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.word_step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.word_step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program_bound

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriverProgramLift
/-! Explicit driver observations agree with the original generic Word observer on the literal agreement query tree, including native Get/Put prefixes and every original KEM gate and root refusal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK E : Type}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem observe_modify
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify (E := E) (KemSK := KemSK) change)).run past =
      (fun reply => (reply, past)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify change := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, bind_apply,
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
    bind_pure_comp, map_bind, bind_map_left]
  rfl

private theorem observe_core (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore
        (n := n) (source := source) (E := E) (KemSK := KemSK) checks query)).run past =
      (fun reply => (reply, sourceObs query reply past)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore checks query := by
  rcases query with ⟨request, word⟩
  cases request with
  | encapsulate key =>
      cases key with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
            QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
            simulateQ_pure, StateT.run_pure, map_pure, sourceObs]
      | some key =>
          by_cases admitted : checks.kemKey (RegistrationRootInput.pqKey key) = true
          · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
              QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
              admitted, ite_true, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
              simulateQ_map, simulateQ_spec_query,
              RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
              RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
              bind_pure_comp, map_apply, Functor.map_map, sourceObs, Prod.map_def, id_eq]
            rfl
          · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
              QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
              admitted, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, map_pure, sourceObs]
  | root request =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.wordRootQuery, StateT.run,
        bind_pure_comp, sourceObs]
      rfl
  | decapsulate ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        simulateQ_pure, StateT.run_pure, map_pure, sourceObs]
  | convertPublic key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
        bind_pure_comp, sourceObs]
      rfl
  | convertSecret role =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
        bind_pure_comp, sourceObs]
      rfl
  | generate role =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
        bind_pure_comp, sourceObs]
      rfl
  | dh request =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
        bind_pure_comp, sourceObs]
      rfl

/-- The literal original agreement AST collects exactly the explicit source-driver root observations. -/
theorem observe_agreement_ast (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) :
    (simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement
        (n := n) (source := source) (E := E) (KemSK := KemSK) checks query)).run past =
      (fun reply => (reply, sourceObs query reply past)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement, simulateQ_bind, StateT.run_bind]
  rw [observe_modify]
  simp only [bind_map_left, map_bind, observe_core]

variable {P I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]

/-- The explicit source agreement observations are exactly the original generic observer over the actual pinned Word interpreter. -/
theorem source_agreement_observer (cfg : Runtime n source P KemSK E base) (index : Nat)
    (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (sourceAgreement cfg index pinned exposed query).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord (sourceWord cfg index pinned exposed))
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks query)).run before := by
  have packed := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord (sourceWord cfg index pinned exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks query) before.1 before.2
  rw [observe_agreement_ast] at packed
  have regrouped := congrArg (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) packed
  simpa only [simulateQ_map, StateT.run, map_apply, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map', sourceAgreement] using regrouped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observe_agreement_ast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observe_agreement_ast

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_agreement_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_agreement_observer

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildAmbient
/-! Actual typed Build retains the original single ambient callback, reply conversion, per-call observations and complete byte Word state. The source compiler and observation layer remain the promoted original definitions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before

/-- Actual typed Build projects to the unchanged original observed Word AST with every reached byte state coordinate retained. -/
theorem typed_build_source (token : Nat) (application : Option (Slice U8))
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((typedH cfg index exposed (.inr (.build token application))).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks cfg.wire
          (.inr (.build token application)))).run (projectObserved cfg.setup.source root before) := by
  have program : RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E)
      cfg.setup cfg.checks cfg.wire (.inr (.build token application)) =
      typedBuildReply <$> ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inr (.build token application))) :
          OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
            (n := n) (source := source) (E := E) (KemSK := KemSK)) (RustM (Option (U64 × alloc.vec.Vec U8)))) := rfl
  rw [program]
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rw [observed_ambient_run]
  have compared := congrArg (fun work => (fun result =>
    (typedBuildReply result.1, ((projectObserved cfg.setup.source root before).1, result.2))) <$> work)
    (build_ambient_source cfg root token application before.2 prior)
  simp only [typedH, liftObservedH, StateT.run, map_apply, simulateQ_map, Functor.map_map,
    Prod.map_def, id_eq, projectObserved] at compared ⊢
  convert compared using 1 <;> rfl

/-- The full typed Build reply and its actual per-call root observations agree under the same original source compiler. -/
theorem build_typed_source (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map (Prod.map id (toObs (interp cfg root))) (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((runObservedH (typedH cfg index exposed (.inr (.build token application)))).run before) =
      (simulateQ (sourceWord cfg index root exposed)
        ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
          (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks cfg.wire
            (.inr (.build token application)))).run [])).run (projW cfg.setup.source root before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
  have compared := congrArg (fun work => (fun result => ((result.1, result.2.1), result.2.2)) <$> work)
    (typed_build_source cfg index root exposed token application ([], before) prior)
  simpa only [runObservedH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    projectObserved, toObs, List.map_nil, observedWord, interp] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typed_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typed_build_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_typed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_typed_source

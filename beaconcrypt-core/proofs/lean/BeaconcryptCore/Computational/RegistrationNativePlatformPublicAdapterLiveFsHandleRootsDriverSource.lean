-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsKernelLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRootProgramLift
/-! The original root-reference source driver runs the actual pinned Word agreement service with its literal conditional root observations. Its private source map and full native, provider, receipt and cache state are retained for exact driver transport. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- Per-call source observations record only the actual fixed root replies in their original order. -/
noncomputable def sourceObs : (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) →
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query →
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs → RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
  | (.root request, _), reply, before =>
      if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then List.append before [reply] else before
  | _, _, before => before

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- The actual original Word agreement retains its per-call root observations and complete byte state. -/
noncomputable def sourceAgreement : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
    (StateT (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) ProbComp) :=
  fun query before => (fun result => (result.1, (sourceObs query result.1 before.1, result.2))) <$>
    (simulateQ (sourceWord cfg index pinned exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks query)).run before.2

/-- The original root-reference source interpreter is flattened over the concrete observed pinned Word agreement. -/
noncomputable def sourceDriver : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
    (StateT (RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (sourceAgreement cfg index pinned exposed)
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source query).run before.1)).run before.2

/-- Every ordinary source-driver branch retains the source map and observations while running its literal original agreement. -/
theorem source_driver_old_run (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) :
    (sourceDriver cfg index pinned exposed (.inr query)).run before =
      (fun result => (result.1, (before.1, (before.2.1, result.2)))) <$>
        (simulateQ (sourceWord cfg index pinned exposed)
          (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks query)).run before.2.2 := by
  rcases query with ⟨request, word⟩
  cases request <;> try cases ordinary
  all_goals
    simp only [sourceDriver, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source,
      QueryImpl.add_apply_inr, RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual,
      simulateQ_map, simulateQ_spec_query, StateT.run, map_apply, Functor.map_map,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track, sourceAgreement,
      sourceObs, Prod.map_def, id_eq]

/-- The source root branch retains the original complete optional reply, pre-clear request, source-map record and Fixed observations. -/
theorem source_driver_root_run (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) :
    (sourceDriver cfg index pinned exposed (.inl selected)).run before =
      (fun result => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.present result.1,
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.record selected.1 selected.2 result.1 before.1,
          (sourceObs (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1), selected.2)
            result.1 before.2.1, result.2)))) <$>
        (simulateQ (sourceWord cfg index pinned exposed)
          (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks
            (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1), selected.2))).run before.2.2 := by
  simp only [sourceDriver, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source,
    QueryImpl.add_apply_inl, RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.source,
    simulateQ_map, simulateQ_spec_query, StateT.run, map_apply, Functor.map_map,
    sourceAgreement, Prod.map_def, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceObs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceObs
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceAgreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceAgreement
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceDriver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceDriver
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_driver_old_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_driver_old_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_driver_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_driver_root_run

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsNativeJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsKemLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds
/-! Ordinary actual Server agreement branches compose the original classical and private KEM leaves. The existing syntax restriction excludes the root branch intercepted by the actual driver. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- Every actual non-root Server agreement core callback projects to the original pinned source compiler. -/
theorem server_core_source (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ (serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server cfg.checks query)).run before) =
      (simulateQ (sourceWord cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore cfg.checks query)).run
          (projW cfg.setup.source pinned before) := by
  rcases query with ⟨request, word⟩
  cases request with
  | convertPublic key =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, serverKernelH, sourceWord] using
        other_leaf_source cfg index pinned exposed (.convertPublic key) before
  | convertSecret role =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, serverKernelH, sourceWord] using
        other_leaf_source cfg index pinned exposed (.convertSecret role) before
  | generate role =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, serverKernelH, sourceWord] using
        other_leaf_source cfg index pinned exposed (.generate role) before
  | dh request =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, serverKernelH, sourceWord] using
        other_leaf_source cfg index pinned exposed (.dh request) before
  | root request => exact False.elim ordinary
  | decapsulate ciphertext => simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
  | encapsulate key =>
      cases key with
      | none => simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
        QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]
      | some key =>
          by_cases admitted : cfg.checks.kemKey (RegistrationRootInput.pqKey key) = true
          · have compared := congrArg (fun work => Prod.map
              (fun result => core.option.Option.Some (PqxdhAcceptedRegistration.ciphertextArray result.1, result.2)) id <$> work)
              (kem_leaf_source cfg index pinned exposed (.inr (RegistrationRootInput.pqKey key)) before)
            simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
              QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
              admitted, ite_true, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
              simulateQ_map, simulateQ_spec_query, StateT.run, map_apply, Functor.map_map, Prod.map_def, id_eq,
              RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, serverKernelH, sourceWord] at compared ⊢
            convert compared using 1 <;> rfl
          · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
              QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
              admitted, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, map_pure, Prod.map_def, id_eq]

/-- The actual ordinary Server callback retains its original request journal, both native masks and exact original agreement core. -/
theorem server_old_source (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (ordinary : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Ordinary query)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before) =
      (simulateQ (sourceWord cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks query)).run
          (projW cfg.setup.source pinned before) := by
  simp only [serverOldH, StateT.run_bind, simulateQ_bind, map_bind,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement]
  rw [← server_request_source cfg index pinned exposed query.1 before]
  simp only [bind_map_left, Prod.map_def, id_eq]
  apply bind_congr
  intro actual
  exact server_core_source cfg index pinned exposed query ordinary actual.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_core_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_core_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_old_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_old_source

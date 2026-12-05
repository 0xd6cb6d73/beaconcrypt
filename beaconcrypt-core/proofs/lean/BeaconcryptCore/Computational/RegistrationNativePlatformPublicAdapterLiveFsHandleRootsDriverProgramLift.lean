-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriverRootLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriver
/-! The actual finite Server driver and native admission project to their literal root-reference source interpreter. The original syntax restriction and invariant are derived at every reached continuation; no caller callback or whole-driver law is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- Every allowed actual Server driver query retains the complete original source projection under its local invariant. -/
theorem server_driver_source (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed query)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index query).run before) =
      (sourceDriver cfg index pinned exposed query).run (projectReference cfg.setup.source pinned before) := by
  cases query with
  | inl selected => exact server_driver_root_source cfg index pinned exposed selected before prior
  | inr selected => exact server_driver_old_source cfg index pinned exposed selected allowed before

private theorem program_lift {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.Allowed)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index) work).run before) =
      (simulateQ (sourceDriver cfg index pinned exposed) work).run (projectReference cfg.setup.source pinned before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← server_driver_source cfg index pinned exposed query head before prior, bind_map_left]
      apply OracleComp.bind_congr_of_forall_mem_support
      intro actual supported
      have preserved := server_driver_inv cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index query before actual prior
        (PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg pinned) _ supported)
      exact ih actual.1 (tail actual.1) actual.2 preserved

/-- The actual bounded Server driver derives its syntax restriction and preserves the exact reached source state on every outcome. -/
theorem server_drive_source (fuel : Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before) =
      (simulateQ (sourceDriver cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run
          (projectReference cfg.setup.source pinned before) :=
  program_lift cfg index pinned exposed _
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds.drive_allowed fuel frame) before prior

/-- Actual native admission retains every failure, divergence and bounded continuation with its exact source state. -/
theorem server_admission_source (fuel : Nat) (result : RustM agreement.AgreementEffect) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel result word)).run before) =
      (simulateQ (sourceDriver cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel result word)).run
          (projectReference cfg.setup.source pinned before) :=
  program_lift cfg index pinned exposed _
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission_allowed fuel result word) before prior

/-- The complete actual Server entry derives its own native admission and finite source driver without a success or whole-method premise. -/
theorem server_entry_source (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (before : List (Option Handle) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before) =
      (simulateQ (sourceDriver cfg index pinned exposed)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run
          (projectReference cfg.setup.source pinned before) :=
  server_admission_source cfg index pinned exposed 9 _ RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_admission_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_admission_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_entry_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_entry_source

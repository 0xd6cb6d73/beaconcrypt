-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriverOldLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsObserved
/-! The actual Server root-driver branch keeps its original Get/Put journal mask before the root leaf saves a snapshot. Its complete root-reference source map, conditional observations and Word state project to the literal original source interpreter. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Projecting the actual pre-leaf native mask preserves current source roots and existing call observations. -/
theorem project_reference_mask (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : List (Option Handle) × StateH n source P KemSK) :
    projectReference crypto value (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) =
      ((projectReference crypto value before).1,
        ((projectReference crypto value before).2.1, byteMask (projectReference crypto value before).2.2)) := rfl

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

/-- The original root agreement core is exactly the checked pinned root leaf, retaining its original trace. -/
theorem source_core_root_run (request : agreement.RootKdfRequest) (word : Word) (before : StateB n source P KemSK) :
    (simulateQ (sourceWord cfg index pinned exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore cfg.checks (.root request, word))).run before =
      (byteLeaf cfg.setup.hmac index pinned request word).run before := by
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
    sourceWord, RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family] using
    byte_leaf_source cfg.setup.hmac index pinned request word
      (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary cfg.setup (ambientB cfg)
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed) before

/-- Even an empty root journal performs the original Get/Put mask before any source leaf snapshot. -/
theorem source_root_journal_run (request : agreement.RootKdfRequest) (before : StateB n source P KemSK) :
    (simulateQ (sourceWord cfg index pinned exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify fun state =>
        {state with server := {state.server with world := {state.server.world with
          requests := state.server.world.requests ++ RegistrationWorldAgreement.recorded (.root request)}}})).run before =
      pure ((), byteMask before) := by
  rw [source_modify_run]
  simp only [RegistrationWorldAgreement.recorded, List.append_nil]
  rfl

/-- The complete original root agreement keeps its pre-leaf native mask and actual pinned root reply. -/
theorem source_root_agreement_run (request : agreement.RootKdfRequest) (word : Word) (before : StateB n source P KemSK) :
    (simulateQ (sourceWord cfg index pinned exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks (.root request, word))).run before =
      (byteLeaf cfg.setup.hmac index pinned request word).run (byteMask before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement, simulateQ_bind, StateT.run_bind]
  rw [source_root_journal_run]
  simp only [pure_bind]
  exact source_core_root_run cfg index pinned exposed request word (byteMask before)

/-- The actual source root-driver branch is the checked byte root controller after its original native mask. -/
theorem source_driver_root_byte_run
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) :
    (sourceDriver cfg index pinned exposed (.inl selected)).run before =
      (byteRootProgram cfg.setup.hmac index pinned selected).run
        (before.1, (before.2.1, byteMask before.2.2)) := by
  rw [source_driver_root_run, source_root_agreement_run]
  simp only [byteRootProgram, StateT.run, sourceObs]
  congr 1
  funext result
  cases result.1 <;> rfl

/-- Every actual Server root-driver query preserves the complete root-reference source projection, including its pre-leaf snapshot boundary. -/
theorem server_driver_root_source
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index (.inl selected)).run before) =
      (sourceDriver cfg index pinned exposed (.inl selected)).run (projectReference cfg.setup.source pinned before) := by
  rw [server_driver_root_run cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed index selected before, source_driver_root_byte_run,
    ← project_reference_mask cfg.setup.source pinned before]
  exact root_program_lift cfg.setup.hmac cfg.setup.source pinned index selected
    (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2))
    (inv_mask cfg.setup.hmac before.2 prior).live

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.project_reference_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.project_reference_mask
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_core_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_core_root_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_root_journal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_root_journal_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_root_agreement_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_root_agreement_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_driver_root_byte_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_driver_root_byte_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_source

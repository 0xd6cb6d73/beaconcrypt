-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsObserverBridge
/-! The original Current source interpreter is flattened over the actual generic Word observer and pinned compiler. Driver, native retention and boundary operations retain the same source root map, observations and complete Word state. -/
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

/-- The original generic Word observer runs over the actual mode-specific pinned compiler. -/
noncomputable def observedWord := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
  RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord (sourceWord cfg index pinned exposed)

/-- The original root-reference Current source retains its private map over the same actual observed Word service. -/
noncomputable def sourceCurrent := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source
    (n := n) (mlSource := source) (E := E) (KemSK := KemSK) cfg.checks)
  (observedWord cfg index pinned exposed)

/-- An actual native ambient callback keeps the generic Word observation list and every private byte suffix. -/
theorem observed_ambient_run
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (observedWord cfg index pinned exposed (.inl query)).run before =
      (fun result => (result.1, (before.1, result.2))) <$> (byteAmbient cfg query).run before.2 := by
  rw [observedWord, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord, StateT.run,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq]
  change (fun result => (result.1, (before.1, result.2))) <$>
    (sourceWord cfg index pinned exposed (.inl query)).run before.2 = _
  rw [source_word_ambient]
  rfl

/-- Current's actual embedded driver is precisely its checked original root-reference source driver. -/
theorem source_current_driver_run (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) :
    (sourceCurrent cfg index pinned exposed (.inl (.inl query))).run before =
      (sourceDriver cfg index pinned exposed query).run before := by
  have coupled : observedWord cfg index pinned exposed ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement cfg.checks =
      sourceAgreement cfg index pinned exposed := by
    funext selected state
    exact (source_agreement_observer cfg index pinned exposed selected state).symm
  rcases before with ⟨roots, rest⟩
  rw [sourceCurrent, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source, StateT.run]
  rw [← QueryImpl.simulateQ_compose, coupled]
  rfl

/-- A Current boundary operation retains the exact private source map while running its original observed Word callback. -/
theorem source_current_boundary_run (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) :
    (sourceCurrent cfg index pinned exposed (.inr query)).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (observedWord cfg index pinned exposed)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.value query)).run before.2 := by
  rcases before with ⟨roots, rest⟩
  rw [sourceCurrent, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
    StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- Current retention uses its literal source root-map lookup and original native retention callback. -/
theorem source_current_retained_run (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) :
    (sourceCurrent cfg index pinned exposed (.inl (.inr ready))).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (observedWord cfg index pinned exposed (.inl (.inr (.retain
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native before.1 ready))))).run before.2 := by
  rcases before with ⟨roots, rest⟩
  rw [sourceCurrent, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.source,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    StateT.run, simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observedWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceCurrent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceCurrent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_driver_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_driver_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_boundary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_boundary_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_retained_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_current_retained_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_ambient_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observed_ambient_run

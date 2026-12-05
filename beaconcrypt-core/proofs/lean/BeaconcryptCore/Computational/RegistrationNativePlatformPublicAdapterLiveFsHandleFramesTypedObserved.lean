-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesTypedSource
/-! The original observed Word stack retains its local observation prefix on certified literal callbacks. This supplies the exact observed typed comparison used by the unchanged raw adapter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)

private theorem typed_frame_literal (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (frame : TypedFrame query) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query := by
  cases query with
  | inl coin => trivial
  | inr command => cases command <;> cases frame <;> trivial

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

theorem observed_typed_run (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observedWord cfg index root exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks
        RegistrationNativeConcreteCodec.wire query)).run before =
      (fun actual => (actual.1, (before.1, actual.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed)
          (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks
            RegistrationNativeConcreteCodec.wire query)).run before.2 := by
  have stacked := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
    (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord cfg index root exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks
      RegistrationNativeConcreteCodec.wire query) before.1 before.2
  rw [observe_typed_literal cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire query allowed before.1] at stacked
  simp only [simulateQ_map, StateT.run_map] at stacked
  have regrouped := congrArg (fun run => (fun result => (result.1.1, (result.1.2, result.2))) <$> run) stacked
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observedWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord,
    Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map'] using regrouped.symm

theorem typed_observed_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (frame : TypedFrame query)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      StateH n source P KemSK) :
    Prod.map id (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved cfg.setup.source root) <$>
      simulateQ (cells cfg root) ((typedH cfg index exposed query).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observedWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks
          RegistrationNativeConcreteCodec.wire query)).run
        (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved cfg.setup.source root before) := by
  rw [observed_typed_run cfg index root exposed query (typed_frame_literal query frame)]
  exact typed_frame_source cfg index root exposed query frame before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observed_typed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.observed_typed_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_observed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_observed_source

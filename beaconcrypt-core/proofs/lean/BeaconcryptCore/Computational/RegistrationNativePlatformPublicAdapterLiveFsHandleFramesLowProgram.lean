-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesTypedObserved
import BeaconcryptCore.Computational.RegistrationNativeHiddenAllocationCore
/-! The unchanged public raw adapter issues only the five typed frame operations in this class. Its syntax-derived certificate and exact observed query laws compose through arbitrary adaptive continuations. -/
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

theorem raw_frame_syntax (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .frames) :
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)).AllQueriesSatisfy TypedFrame := by
  rcases query with ((coin | command) | refused)
  · simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter,
      RegistrationNativeRawAdapter.adapter, allQueriesSatisfy_query_iff, TypedFrame]
  · cases command with
    | create edPin mlPin keyId =>
        simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
          RegistrationNativePlatformPublicAdapterInterface.adapter,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
          RegistrationNativeRawAdapter.adapter]
        split
        all_goals first
          | exact RegistrationNativeHiddenAllocationCore.mapped _ _ TypedFrame
              ((allQueriesSatisfy_query_iff _ _).mpr trivial)
          | exact allQueriesSatisfy_pure _ _
    | bundle owner =>
        simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
          RegistrationNativePlatformPublicAdapterInterface.adapter,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
          RegistrationNativeRawAdapter.adapter]
        exact RegistrationNativeHiddenAllocationCore.mapped _ _ TypedFrame
          ((allQueriesSatisfy_query_iff _ _).mpr trivial)
    | hmac key message =>
        simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
          RegistrationNativePlatformPublicAdapterInterface.adapter,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
          RegistrationNativeRawAdapter.adapter, allQueriesSatisfy_query_iff, TypedFrame]
    | hash bytes =>
        simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
          RegistrationNativePlatformPublicAdapterInterface.adapter,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
          RegistrationNativeRawAdapter.adapter, allQueriesSatisfy_query_iff, TypedFrame]
    | _ => cases belongs
  · cases belongs

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

theorem typed_program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (safe : work.AllQueriesSatisfy TypedFrame)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      StateH n source P KemSK) :
    Prod.map id (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved cfg.setup.source root) <$>
      simulateQ (cells cfg root) ((simulateQ (typedH cfg index exposed) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.observedWord cfg index root exposed)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks
          RegistrationNativeConcreteCodec.wire) work)).run
        (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved cfg.setup.source root before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind, map_bind]
      rw [← typed_observed_source cfg index root exposed query head before, bind_map_left]
      exact bind_congr fun result => ih result.1 (tail result.1) result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.raw_frame_syntax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.raw_frame_syntax
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_program_source

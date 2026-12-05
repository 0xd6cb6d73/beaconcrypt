-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRawCompiler
/-! Exact return-map and pure-query laws for the original service compilers retain the same complete replay state. These algebraic laws introduce no source, safety or execution certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

theorem raw_typed_query_map {A : Type}
    (handler : QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT (ObservedSlotState n source P KemSK) (OracleComp ServiceSpec)))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (post : RegistrationNativeRawAdapter.TypedSpec.Range query → A)
    (before : ObservedSlotState n source P KemSK) :
    (simulateQ handler (post <$> (RegistrationNativeRawAdapter.TypedSpec.query query :
      OracleComp RegistrationNativeRawAdapter.TypedSpec _))).run before =
      Prod.map post id <$> (handler query).run before := by
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

theorem raw_service_map {A B : Type} (post : A → B)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp ServiceSpec A) (before : Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    (simulateQ (randomKnownReduction decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position) (post <$> work))).run before =
      Prod.map post id <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position) work)).run before := by
  rw [simulateQ_map, simulateQ_map, StateT.run_map]
  rfl

theorem raw_service_map_stamped {A B C : Type} (post : A → B)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (work : OracleComp ServiceSpec A) (before : Nat × (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) :
    (simulateQ (stampedKnownReduction stamp decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position) (post <$> work))).run before =
      Prod.map post id <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position) work)).run before := by
  rw [simulateQ_map, simulateQ_map, StateT.run_map]
  rfl

theorem raw_service_pure {A : Type} (value : A)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (before : Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    (simulateQ (randomKnownReduction decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position) (pure value : OracleComp ServiceSpec A))).run before =
      pure (value, before) := by
  rw [simulateQ_pure, simulateQ_pure, StateT.run_pure]

theorem raw_service_pure_stamped {A C : Type} (value : A)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (before : Nat × (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) :
    (simulateQ (stampedKnownReduction stamp decode crypto)
      (simulateQ (evaluateCells kdf world stop direction position) (pure value : OracleComp ServiceSpec A))).run before =
      pure (value, before) := by
  rw [simulateQ_pure, simulateQ_pure, StateT.run_pure]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_typed_query_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_typed_query_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_typed_query_map includes [
  simulateQ_map,
  StateT.run_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map includes [
  simulateQ_map,
  StateT.run_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map_stamped includes [
  simulateQ_map,
  StateT.run_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure includes [
  simulateQ_pure,
  StateT.run_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_pure_stamped includes [
  simulateQ_pure,
  StateT.run_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

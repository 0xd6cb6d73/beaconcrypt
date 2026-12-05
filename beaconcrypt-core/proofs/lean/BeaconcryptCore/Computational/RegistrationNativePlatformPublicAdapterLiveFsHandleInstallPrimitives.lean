-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-! Actual native record primitives preserve their source counters and shared cache while interpreting installed opaque kernels. The complete native, provider, receipt and pinned-root state is retained at the original unmasked record boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The original complete Word lens runs the actual native record primitive on its existing shared counters and cache. -/
noncomputable def bytePrimitive : QueryImpl RawCtxMixedOwner.NativeSpec
    (StateT (StateB n source P KemSK) ProbComp) := fun query before =>
  (fun result => (result.1,
    ((({before.1.1.1 with server := {before.1.1.1.server with world := {before.1.1.1.server.world with
      world := ({before.1.1.1.server.world.world.1 with primitive := result.2}, before.1.1.1.server.world.world.2)}}},
      before.1.1.2), before.1.2), before.2))) <$>
    (PqxdhRecordLiftWorld.primitives setup codec query).run before.1.1.1.server.world.world.1.primitive

/-- Every actual native record primitive projects its unchanged reply and complete reached Word state to the original primitive lens. -/
theorem primitive_source (root : PqxdhSecretInputKdf.RootOutput)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((primitiveH setup codec query).run before) =
      (bytePrimitive setup codec query).run (projW setup.source root before) := by
  simp only [primitiveH, worldWorkH, nativeWorkH, StateT.run, simulateQ_map, coins_eval,
    Functor.map_map, bytePrimitive, Prod.map_def, id_eq, projW, renderWord,
    native_world_render, world_primitive_render]
  rfl


/-- The original shared callbacks use the same bare World hash and native record primitive lenses. -/
noncomputable def byteShared : QueryImpl MldsaSharedNative.Spec (StateT (StateB n source P KemSK) ProbComp)
  | .inl query => byteWorld (.inr (.hash query.2))
  | .inr query => bytePrimitive setup codec query

/-- Every actual shared source callback preserves its reply and full reached byte carrier. -/
theorem shared_source (root : PqxdhSecretInputKdf.RootOutput)
    (query : MldsaSharedNative.Spec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((sharedH setup codec query).run before) =
      (byteShared setup codec query).run (projW setup.source root before) := by
  cases query with
  | inl query => exact word_hash_render setup.source root query.2 before
  | inr query => exact primitive_source setup codec root query before

/-- The complete unchanged shared callback program projects through the concrete primitive laws without a caller program equation. -/
theorem shared_program_source {Value : Type} (root : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp MldsaSharedNative.Spec Value) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((simulateQ (sharedH setup codec) work).run before) =
      (simulateQ (byteShared setup codec) work).run (projW setup.source root before) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (projW setup.source root)
    (shared_source setup codec root) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.bytePrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.bytePrimitive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.primitive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.primitive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteShared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteShared
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.shared_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.shared_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.shared_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.shared_program_source

-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallPrimitives
/-! Original record callback bookkeeping preserves every source field and appends the actual reached marker. The concrete shared callback program is projected before that marker, retaining its complete primitive cache and counters. -/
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

/-- The complete original byte carrier records the callback kind and its actual optional native KDF charge. -/
noncomputable def byteRecordKind (kind : RegistrationWorldAgreement.RecordCall) (charge : Bool) :
    StateT (StateB n source P KemSK) ProbComp Unit := fun before =>
  let current := before.1.1.1
  let environment := current.server.world
  let world := environment.world.1
  let counters := if charge then {world.primitive.1 with native := Function.update world.primitive.1.native RawCtxMixedOwner.CallKind.kdf (world.primitive.1.native .kdf + 1)}
    else world.primitive.1
  let after := {environment with recordRequests := environment.recordRequests ++ [kind], world := ({world with primitive := (counters, world.primitive.2)}, environment.world.2)}
  pure ((), ((({current with server := {current.server with world := after}}, before.1.1.2), before.1.2), before.2))

/-- Actual bookkeeping projects the original chronological marker and charge while retaining the full Word suffix. -/
theorem record_kind_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (kind : RegistrationWorldAgreement.RecordCall) (charge : Bool)
    (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((recordKindH kind charge).run before) =
      (byteRecordKind kind charge).run (projW crypto root before) := by
  simp only [recordKindH, nativeWorkH, StateT.run, simulateQ_pure, map_pure,
    byteRecordKind, Prod.map_def, id_eq, projW, renderWord]
  cases charge <;> rfl


variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The original callback AST runs through its exact shared byte service before recording its reached kind. -/
noncomputable def byteRecordCallbacks : QueryImpl RegistrationRecordPrimitives.Spec
    (StateT (StateB n source P KemSK) ProbComp) := fun query => do
  let reply ← simulateQ (byteShared setup codec) (RegistrationRecordPrimitives.callbacks setup.source query)
  byteRecordKind (RegistrationWorldAgreement.recordCall query) false
  pure reply

/-- Every unchanged original record callback projects its complete source reply and reached Word state. -/
theorem record_callbacks_source (root : PqxdhSecretInputKdf.RootOutput)
    (query : RegistrationRecordPrimitives.Spec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((recordCallbacksH setup codec query).run before) =
      (byteRecordCallbacks setup codec query).run (projW setup.source root before) := by
  simp only [recordCallbacksH, byteRecordCallbacks, StateT.run_bind, StateT.run_pure,
    simulateQ_bind, simulateQ_pure, map_bind]
  rw [← shared_program_source setup codec root (RegistrationRecordPrimitives.callbacks setup.source query) before]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  have compared := congrArg (fun work => Prod.map (fun _ => actual.1) id <$> work)
    (record_kind_source setup.source root (RegistrationWorldAgreement.recordCall query) false actual.2)
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map_def, id_eq] using compared


/-- Every unchanged record program retains its complete original Word state under the concrete callback projection. -/
theorem record_program_source {Value : Type} (root : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp RegistrationRecordPrimitives.Spec Value) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((simulateQ (recordCallbacksH setup codec) work).run before) =
      (simulateQ (byteRecordCallbacks setup codec) work).run (projW setup.source root before) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (projW setup.source root)
    (record_callbacks_source setup codec root) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteRecordKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteRecordKind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_kind_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_kind_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteRecordCallbacks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteRecordCallbacks
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_callbacks_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_callbacks_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_program_source

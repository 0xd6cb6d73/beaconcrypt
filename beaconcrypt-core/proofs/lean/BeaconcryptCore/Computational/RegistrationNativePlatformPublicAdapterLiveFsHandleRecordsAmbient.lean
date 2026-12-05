-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsRecordSource
/-! The complete ordinary source record is the original configured ambient callback, with its actual native mask and unchanged private Word suffix. This bridge unfolds only the thin record lens and native packing. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)
omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

theorem source_record_ambient_run (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateB n source P KemSK) :
    (sourceRecord cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route query).run before =
      (fun result => (result.1, ((result.2, before.1.2), before.2))) <$>
        (ambientB cfg (.inr (.record query))).run before.1.1 := by
  rcases query with (input | raw) | ⟨owner, (plaintext | raw)⟩
  all_goals
    simp only [sourceRecord, byteRecordWork, ambientB,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformOrdinaryKemHandler.record, RegistrationNativePlatformOrdinaryKemHandler.world,
      RegistrationNativePlatformPackedState.pack, StateT.run, map_apply, Functor.map_map, Prod.map_def, id_eq]
  · rfl
  · rfl
  · cases found : before.1.1.1.beacons[owner]? with
    | none => rfl
    | some selected => simp only [map_apply, Functor.map_map, Prod.map_def, id_eq]; rfl
  · cases found : before.1.1.1.beacons[owner]? with
    | none => rfl
    | some selected => simp only [map_apply, Functor.map_map, Prod.map_def, id_eq]; rfl

theorem record_ambient_source (root : PqxdhSecretInputKdf.RootOutput)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero cfg.setup.source root)
      ((recordH cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route query).run before) =
      (fun result => (result.1, ((result.2, (projW cfg.setup.source root before).1.2), (projW cfg.setup.source root before).2))) <$>
        (ambientB cfg (.inr (.record query))).run (projW cfg.setup.source root before).1.1 := by
  rw [record_source, source_record_ambient_run]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.source_record_ambient_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.source_record_ambient_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_ambient_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_ambient_source

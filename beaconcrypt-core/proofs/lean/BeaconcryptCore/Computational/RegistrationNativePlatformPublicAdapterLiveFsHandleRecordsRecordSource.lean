-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsRecordMask
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsInvariant
/-! Complete ordinary records retain their original source mask and public-to-physical Beacon owner lookup. The concrete uniform law removes only the getter's entrance mask and preserves every reached operational effect. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (root : PqxdhSecretInputKdf.RootOutput)
variable (route : RawCtxServerRouting.SenderDecoder)

noncomputable def sourceRecord : QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O)
    (StateT (StateB n source P KemSK) ProbComp)
  | .inl query => fun before => Prod.map id byteMask <$> (byteRecordWork setup codec reserve route (.inl query)).run before
  | .inr (owner, .inl plaintext) => fun before => match before.1.1.1.beacons[owner]? with
    | none => pure (none, byteMask before)
    | some selected => Prod.map id byteMask <$>
        (byteRecordWork setup codec reserve route (.inr (selected.worldOwner, .inl plaintext))).run before
  | .inr (owner, .inr raw) => fun before => match before.1.1.1.beacons[owner]? with
    | none => pure (.None, byteMask before)
    | some selected => Prod.map id byteMask <$>
        (byteRecordWork setup codec reserve route (.inr (selected.worldOwner, .inr raw))).run before

theorem record_source (query : PqxdhRecordLiftInterface.RecordQuery) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ (CellService.worldZero setup.source root)
      ((recordH setup codec reserve route query).run before) =
      (sourceRecord setup codec reserve route query).run (projW setup.source root before) := by
  cases query with
  | inl query => exact finish_record_work_source setup codec reserve root route (.inl query) before
  | inr query =>
    rcases query with ⟨owner, (plaintext | raw)⟩
    all_goals
      simp only [recordH, StateT.run_bind, get_native_run, pure_bind, sourceRecord]
      dsimp only [StateT.run]
      have owners : (projW setup.source root before).1.1.1.beacons = (maskNativeH before.1.1).beacons := rfl
      rw [owners]
      cases found : (maskNativeH before.1.1).beacons[owner]? with
      | none =>
        simp only [pure_apply, simulateQ_pure, map_pure, Prod.map_def, id_eq, word_mask_render]
      | some selected =>
        dsimp only
        first
        | have compared := finish_record_work_source setup codec reserve root route
            (.inr (selected.worldOwner, .inl plaintext)) ((maskNativeH before.1.1, before.1.2), before.2)
          rw [word_mask_render] at compared
          exact compared.trans (byte_record_work_mask_input setup codec reserve route
            (.inr (selected.worldOwner, .inl plaintext)) (projW setup.source root before)).symm
        | have compared := finish_record_work_source setup codec reserve root route
            (.inr (selected.worldOwner, .inr raw)) ((maskNativeH before.1.1, before.1.2), before.2)
          rw [word_mask_render] at compared
          exact compared.trans (byte_record_work_mask_input setup codec reserve route
            (.inr (selected.worldOwner, .inr raw)) (projW setup.source root before)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.record_source

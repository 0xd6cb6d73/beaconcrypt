-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotLenses
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotLocality

/-! Replacing the reached current World preserves the full original Native/provider/root-cache and chronological receipt state. A moving current cut retains passive markers by their internally derived cache locality; older receipts retain their own fixed cuts. Both actual world-work run equations use the actual body's complete result with no caller body certificate. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- Commit only the reached current record World and preserve all other original Slot state. -/
def replaceRecord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (record : RecordState n) (before : State n source P KemSK) : State n source P KemSK :=
  (({ before.1.1 with server := { before.1.1.server with
    world := { before.1.1.server.world with world := record } } }, before.1.2), before.2)

/-- The literal original handle-state World commit has the same complete tuple association. -/
def replaceSourceRecord {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (record : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  (({ before.1.1 with server := { before.1.1.server with
    world := { before.1.1.server.world with world := record } } }, before.1.2), before.2)

/-- The actual Slot world callback commits the complete reached World and its original reply once. -/
theorem world_work_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RecordState n) (OracleComp ServiceSpec) A) (before : State n source P KemSK) :
    (worldWork work).run before =
      (fun result => (result.1, replaceRecord result.2 before)) <$> work.run before.1.1.server.world.world := by
  simp only [worldWork, nativeWork, StateT.run, Functor.map_map]
  rfl

/-- The literal original World callback has the same actual-body/full-State commit equation. -/
theorem source_world_work_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n)
      (OracleComp (CellService.Spec + unifSpec)) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH work).run before =
      (fun result => (result.1, replaceSourceRecord result.2 before)) <$> work.run before.1.1.server.world.world := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, Functor.map_map]
  rfl

/-- Actual current-cut growth retains every old passive marker and complete historical/root/provider field. -/
theorem replace_record_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (beforeCache afterCache : CtxRO.QueryCache)
    (record : RecordState n) (before : State n source P KemSK)
    (oldDomain : Cache.Domain key before.1.1.server.world.world.primitive.2 beforeCache)
    (newDomain : Cache.Domain key record.primitive.2 afterCache)
    (present : StateCaches key beforeCache before) (extension : beforeCache ≤ afterCache)
    (markers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests) :
    projectState key afterCache (replaceRecord record before) =
      replaceSourceRecord (projectRecord key afterCache record) (projectState key beforeCache before) := by
  have old := Cache.restrict_current key before.1.1.server.world.world.primitive.2 beforeCache oldDomain
  have newer := Cache.restrict_current key record.primitive.2 afterCache newDomain
  have sameMarkers := Cache.local_extension key before.1.1.server.world.world.primitive.2
    before.1.1.server.world.recordRequests beforeCache afterCache oldDomain extension markers
  have history : before.1.2.2.map (projectRead key afterCache) = before.1.2.2.map (projectRead key beforeCache) := by
    apply List.map_congr_left
    intro entry member
    exact (project_read_cache key beforeCache afterCache entry (present.2 entry member) extension).symm
  simp only [projectState, projectWord, projectNative, projectEnvironment, replaceRecord,
    replaceSourceRecord, newer, old, sameMarkers, history]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceSourceRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceSourceRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.world_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.world_work_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_world_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_world_work_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_extension,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_read_cache]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replaceRecord excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

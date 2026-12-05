-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotEnv
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotReads

/-! Actual state operations retain provider, permanent root receipts, root cache and fresh reached native effects. Platform callbacks keep their complete state and original coins. Local Beacon/frontend fields commit only over the fresh native state; current uniform masks never rewrite historical receipt copies. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Native work updates only the current native coordinate and retains the full provider/history/root tuple. -/
noncomputable def nativeWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (Native n source P) (OracleComp ServiceSpec) A) : ServiceM n source P KemSK A := fun before =>
  (fun result => (result.1, ((result.2, before.1.2), before.2))) <$> work.run before.1.1

/-- World work replaces only the complete reached record/storage/primitive state inside Native. -/
noncomputable def worldWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RecordState n) (OracleComp ServiceSpec) A) : ServiceM n source P KemSK A :=
  nativeWork fun before =>
    (fun result => (result.1, {before with server := {before.server with world :=
      {before.server.world with world := result.2}}})) <$> work.run before.server.world.world

/-- Actual platform work retains every failure poststate and forwards its original coins without a World counter charge. -/
noncomputable def platformWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT P ProbComp A) : ServiceM n source P KemSK A :=
  nativeWork fun before =>
    (fun result => (result.1, {before with platform := result.2})) <$>
      simulateQ ctxQueries (simulateQ Known.coin (work.run before.platform))

/-- The actual Get boundary masks only the current native uniform coordinate. -/
noncomputable def getNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type} :
    ServiceM n source P KemSK (Native n source P) :=
  nativeWork fun before => pure (maskNative before, maskNative before)

/-- The actual Put boundary retains the reached provider/history/root tuple and masks only the supplied current Native. -/
noncomputable def putNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (after : Native n source P) : ServiceM n source P KemSK Unit :=
  nativeWork fun _ => pure ((), maskNative after)

/-- Get's exact operational state retains the complete existing provider, historical receipts and root cache. -/
theorem get_native_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : State n source P KemSK) :
    getNative.run before = pure (maskNative before.1.1, ((maskNative before.1.1, before.1.2), before.2)) := by
  simp only [getNative, nativeWork, StateT.run, map_pure]

/-- Put's exact operational state uses the actual incoming provider/history/root coordinates. -/
theorem put_native_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (after : Native n source P) (before : State n source P KemSK) :
    (putNative after).run before = pure ((), ((maskNative after, before.1.2), before.2)) := by
  simp only [putNative, nativeWork, StateT.run, map_pure]

/-- Full Get source restoration preserves its returned Native and complete lower state. -/
theorem get_native_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    Prod.map (projectNative key cache) (projectState key cache) <$>
      simulateQ (evaluateCells crypto world stop direction ordinal) (getNative.run before) =
    simulateQ Known.coin (simulateQ (CellService.impl crypto world stop + CellService.coins)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH.run (projectState key cache before))) := by
  simp only [getNative, nativeWork, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run,
    simulateQ_pure, map_pure, Prod.map_def, projectState, projectWord, mask_native_source]

/-- Full Put source restoration keeps every old receipt and provider field at the original mask boundary. -/
theorem put_native_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache) (after : Native n source P) (before : State n source P KemSK) :
    Prod.map id (projectState key cache) <$>
      simulateQ (evaluateCells crypto world stop direction ordinal) ((putNative after).run before) =
    simulateQ Known.coin (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH (projectNative key cache after)).run
        (projectState key cache before))) := by
  simp only [putNative, nativeWork, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run,
    simulateQ_pure, map_pure, Prod.map_def, id_eq, projectState, projectWord, mask_native_source]

/-- Actual platform callbacks preserve their full reached P and literal coin computation at the complete source state. -/
theorem platform_work_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache) (work : StateT P ProbComp A) (before : State n source P KemSK) :
    Prod.map id (projectState key cache) <$>
      simulateQ (evaluateCells crypto world stop direction ordinal) ((platformWork work).run before) =
    simulateQ Known.coin (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work).run
        (projectState key cache before))) := by
  simp only [platformWork, nativeWork, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run,
    simulateQ_map, evaluate_ctx, original_coins_source, Functor.map_map]
  rfl

/-- The original Beacon body commits local owners/metadata over the fresh reached Native, including all source callback effects. -/
noncomputable def beaconWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT Env (ServiceM n source P KemSK)) A) : ServiceM n source P KemSK A := do
  let before ← getNative
  let result ← (work.run before.beacons).run (envPart before.server.world)
  let current ← getNative
  putNative {current with
    beacons := result.1.2
    server := {current.server with world := withEnv current.server.world result.2}}
  pure result.1.1

/-- The original root-reference frontend commits only after its body reaches the current complete Native. -/
noncomputable def frontendWork {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (ServiceM n source P KemSK) A) : ServiceM n source P KemSK A := do
  let before ← getNative
  let result ← work.run (frontendPart before.server)
  let current ← getNative
  putNative {current with server := withFrontend current.server result.2}
  pure result.1

/-- The complete Beacon wrapper commits over the ACTUAL body poststate, including all reached platform, provider and historical source effects. -/
theorem beacon_work_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT Env (ServiceM n source P KemSK)) A) (before : State n source P KemSK) :
    (beaconWork work).run before =
      (do
        let started := maskNative before.1.1
        let result ← ((work.run started.beacons).run (envPart started.server.world)).run
          ((started, before.1.2), before.2)
        let current := maskNative result.2.1.1
        let committed := {current with
          beacons := result.1.1.2
          server := {current.server with world := withEnv current.server.world result.1.2}}
        pure (result.1.1.1, ((maskNative committed, result.2.1.2), result.2.2))) := by
  simp only [beaconWork, StateT.run_bind, get_native_run, put_native_run, StateT.run_pure, pure_bind]

/-- The complete frontend wrapper keeps the ACTUAL reached body World/environment/platform rather than an earlier snapshot. -/
theorem frontend_work_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (ServiceM n source P KemSK) A) (before : State n source P KemSK) :
    (frontendWork work).run before =
      (do
        let started := maskNative before.1.1
        let result ← (work.run (frontendPart started.server)).run ((started, before.1.2), before.2)
        let current := maskNative result.2.1.1
        let committed := {current with server := withFrontend current.server result.1.2}
        pure (result.1.1, ((maskNative committed, result.2.1.2), result.2.2))) := by
  simp only [frontendWork, StateT.run_bind, get_native_run, put_native_run, StateT.run_pure, pure_bind]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.get_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.get_native_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.put_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.put_native_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.get_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.get_native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.put_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.put_native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beaconWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beaconWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontendWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontendWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beacon_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beacon_work_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_work_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_ctx,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beacon_work_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.get_native_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.put_native_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

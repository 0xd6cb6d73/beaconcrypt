-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningPrepare
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordFinishPost

/-! Actual typed Beacon installation retains its original owner-admission branches, ONE internal administrative charge and postcallback current-only mask. Complete provider/history/root/CTX fields remain present. Application copy and local phase/rejection continuations remain separate; this leaf adds no source/frame/poststate caller certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private def maskWord (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def maskSourceWord (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

private theorem mask_word_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (maskWord before) = maskSourceWord (projectState key cache before) := rfl

private theorem beacon_install_cut (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : RecordState n) :
    (installBeaconKernel owner shell kernel before).2.primitive.2 = before.primitive.2 := by
  unfold installBeaconKernel
  dsimp only
  split <;> rfl

private theorem beacon_install_primitive (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : RecordState n) :
    (installBeaconKernel owner shell kernel before).2.primitive = (chargeKind .administrative before).primitive := by
  unfold installBeaconKernel
  dsimp only
  split <;> rfl

private theorem replace_same_cut_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (record : RecordState n) (before : State n source P KemSK)
    (same : record.primitive.2 = before.1.1.server.world.world.primitive.2) :
    projectState key cache (replaceRecord record before) =
      replaceSourceRecord (projectRecord key cache record) (projectState key cache before) := by
  simp only [projectState, projectWord, projectNative, projectEnvironment, replaceRecord, replaceSourceRecord, same]

private theorem install_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The original typed Beacon guard runs after its one administrative charge, and only current uniform accounting is masked after the actual outcome. -/
noncomputable def beaconInstallWord (owner : Nat) (shell : BeaconShell) (kernel : Kernel) :
    ServiceM n source P KemSK Bool := fun before =>
  let installed := installBeaconKernel owner shell kernel before.1.1.server.world.world
  pure (installed.1, maskWord (replaceRecord installed.2 before))

/-- Component interpretation restores the complete original charged/masked typed Beacon result and full unchanged CTX with no source/frame condition. -/
theorem beacon_install_word_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((beaconInstallWord owner shell kernel).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallKernelH owner shell
          (projectKernel key kernel)).run (projectState key ctx.2.cache before)) := by
  simp only [beaconInstallWord, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallKernelH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
    StateT.run, simulateQ_pure, install_pure_apply, map_pure]
  rw [mask_word_source, replace_same_cut_source key ctx.2.cache _ before
    (beacon_install_cut owner shell kernel before.1.1.server.world.world)]
  have restored := congrArg (fun result : Bool × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n =>
    (pure ((result.1, maskSourceWord (replaceSourceRecord result.2 (projectState key ctx.2.cache before))), ctx) : ProbComp _))
      (install_beacon_source key ctx.2.cache owner shell kernel before.1.1.server.world.world)
  have current : (projectState key ctx.2.cache before).1.1.server.world.world =
      projectRecord key ctx.2.cache before.1.1.server.world.world := rfl
  simpa only [Prod.map_def, id_eq, current, maskSourceWord, replaceSourceRecord] using restored

/-- Every actual typed Beacon outcome preserves all current and historical prefix fields after its one charge and original current mask. -/
theorem beacon_install_state_prefix (key : CtxKey) (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    PrefixInv key ctx (maskWord (replaceRecord (installBeaconKernel owner shell kernel before.1.1.server.world.world).2 before)) := by
  have charged := charge_state_prefix .administrative key before ctx held
  have installed : PrefixInv key ctx
      (replaceRecord (installBeaconKernel owner shell kernel before.1.1.server.world.world).2 before) := by
    simpa only [PrefixInv, StateCaches, NativeLocal, RecordLocal, replaceRecord, beacon_install_primitive] using charged
  exact BuildPreservation.mask_word_prefix key ctx _ installed

/-- Actual supported typed Beacon installation derives its complete combined post-prefix from only the incoming local prefix. -/
theorem beacon_install_word_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((beaconInstallWord owner shell kernel).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  simp only [beaconInstallWord, StateT.run, simulateQ_pure, install_pure_apply,
    support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact beacon_install_state_prefix key owner shell kernel before ctx held

/-- Typed installation changes no CTX coordinate or current cache cut; its charged counters and guarded World owner change remain fully retained. -/
theorem beacon_install_word_frame
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((beaconInstallWord owner shell kernel).run before))).run ctx)) :
    result.2 = ctx ∧ result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  simp only [beaconInstallWord, StateT.run, simulateQ_pure, install_pure_apply,
    support_pure, Set.mem_singleton_iff] at supported
  subst result
  refine ⟨rfl, ?_⟩
  change (installBeaconKernel owner shell kernel before.1.1.server.world.world).2.primitive.2 = _
  exact beacon_install_cut owner shell kernel before.1.1.server.world.world

/-- Actual persistent typed installation retains both detached Beacon layers and prior observations around the same reached complete Word. -/
noncomputable def beaconInstallBase (owner : Nat) (shell : BeaconShell) (kernel : Kernel) :
    InitialOpening.BeaconM n source P KemSK Bool := fun owners environment before =>
  (fun result => (((result.1, owners), environment), (before.1, result.2))) <$>
    (beaconInstallWord owner shell kernel).run before.2

/-- The literal local/observed wrapper retains the complete interpreted installation tuple and full CTX poststate. -/
theorem beacon_install_base_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((beaconInstallBase owner shell kernel).run owners).run environment).run before))).run ctx =
      (fun result => ((((result.1.1, owners), environment), (before.1, result.1.2)), result.2)) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((beaconInstallWord owner shell kernel).run before.2))).run ctx := by
  simp only [beaconInstallBase, StateT.run, simulateQ_map]
  exact StateT.run_map _ _ _

/-- Actual typed installation restores every original local/observed/Word field together with full unchanged CTX, without an invariant or callback premise. -/
theorem beacon_install_base_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((beaconInstallBase owner shell kernel).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconBaseH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallKernelH owner shell
                (projectKernel key kernel)))).run owners).run (projectEnv key ctx.2.cache environment)).run
                  (before.1, projectState key ctx.2.cache before.2)) := by
  have lower := beacon_install_word_source decode ctxCrypto key crypto world stop direction ordinal
    owner shell kernel before.2 ctx
  have mapped := congrArg (fun work => (fun result =>
    ((((result.1.1, owners), projectEnv key result.2.2.cache environment), (before.1, result.1.2)), result.2)) <$> work) lower
  rw [beacon_install_base_run, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_base_run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run]
  simpa only [simulateQ_map, Functor.map_map] using mapped

/-- The actual observed typed installer derives the full reached prefix and preserves detached marker locality at its internally unchanged current cut. -/
theorem beacon_install_base_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((Bool × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((beaconInstallBase owner shell kernel).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [beacon_install_base_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have post := beacon_install_word_prefix decode ctxCrypto key crypto world stop direction ordinal
    owner shell kernel before.2 ctx held raw reached
  have frame := beacon_install_word_frame decode ctxCrypto key crypto world stop direction ordinal
    owner shell kernel before.2 ctx raw reached
  refine ⟨post, ?_⟩
  change Cache.SourceLocal key raw.1.2.1.1.server.world.world.primitive.2 environment.recordRequests
  rw [frame.2]
  exact localMarkers

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_state_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_state_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallWord excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_beacon_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_state_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_state_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallBase includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallWord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallBase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_base_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_word_frame]

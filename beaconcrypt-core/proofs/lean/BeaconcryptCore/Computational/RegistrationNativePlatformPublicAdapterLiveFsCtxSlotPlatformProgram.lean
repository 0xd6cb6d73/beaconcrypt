-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialAllocationSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPlatformPrefix

/-! Every adaptive configured platform program runs with the actual complete P state and rejoins it over the reached Word. The transport retains all branches and the original probability work, without a mask, World charge or caller program/source certificate. Actual encoders and record helpers supply their original extracted AST internally. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A B : Type}

private theorem platform_apply (work : StateT P ProbComp A) (before : State n source P KemSK) :
    platformWork work before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

private theorem bind_apply {S Value Next : Type} {m : Type → Type} [Monad m]
    (work : StateT S m Value) (next : Value → StateT S m Next) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem platform_bind (work : StateT P ProbComp A) (next : A → StateT P ProbComp B) :
    (platformWork (work >>= next) : ServiceM n source P KemSK B) =
      (platformWork work >>= fun value => platformWork (next value)) := by
  funext before
  simp only [bind_apply, platform_apply, StateT.run_bind, simulateQ_bind, map_bind,
    bind_map_left]
  rfl

private theorem pure_apply {S Value : Type} {m : Type → Type} [Monad m]
    (value : Value) (before : S) : (pure value : StateT S m Value) before = pure (value, before) := rfl

private theorem platform_pure (value : A) :
    (platformWork (pure value) : ServiceM n source P KemSK A) = pure value := by
  funext before
  simp only [platform_apply, StateT.run_pure, simulateQ_pure, map_pure, pure_apply]
  rfl

/-- Every adaptive configured callback program retains its actual full platform state in the complete Word. -/
theorem platform_program {J : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec A) :
    simulateQ (fun query => (platformWork (implementation query) : ServiceM n source P KemSK _)) work =
      platformWork (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, platform_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, ih, platform_bind]

private def sourcePlatformCommit (after : P)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  (({before.1.1 with platform := after}, before.1.2), before.2)

private theorem native_platform_apply (work : StateT P ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work before =
      (fun result => (result.1, sourcePlatformCommit result.2 before)) <$>
        simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins (work.run before.1.1.platform) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, Functor.map_map]
  rfl

private theorem native_platform_bind (work : StateT P ProbComp A) (next : A → StateT P ProbComp B) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (work >>= next) :
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) B) =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work >>= fun value =>
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (next value)) := by
  funext before
  simp only [bind_apply, native_platform_apply, StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]
  rfl

private theorem native_platform_pure (value : A) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (pure value) :
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A) =
      pure value := by
  funext before
  simp only [native_platform_apply, StateT.run_pure, simulateQ_pure, map_pure, pure_apply]
  rfl

/-- The original full Word callback runs the same arbitrary platform AST without dropping any native coordinate. -/
theorem native_platform_program {J : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec A) :
    simulateQ (fun query => (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH
      (implementation query) : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK) _)) work =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, native_platform_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, ih, native_platform_bind]

/-- Every actual adaptive platform AST preserves the full original Word and entire unchanged CTX state in both modes. -/
theorem platform_program_source {J : Type} {spec : OracleSpec J}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (fun query => platformWork (implementation query)) work).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (fun query => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH
          (implementation query)) work).run (projectState key ctx.2.cache before)) := by
  rw [platform_program, native_platform_program, Initial.slot_platform_run, Initial.native_platform_run]
  simp only [Functor.map_map, commit_platform_source]
  rfl

/-- Actual adaptive platform callback support derives its complete post-prefix with no caller postcondition. -/
theorem platform_program_prefix {J : Type} {spec : OracleSpec J}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (fun query => platformWork (implementation query)) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  exact platform_work_prefix real decode ctxCrypto key crypto world stop direction ordinal
    (simulateQ implementation work) before ctx held result
    (by simpa only [platform_program] using supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_platform_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_platform_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_platform_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.slot_platform_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_platform_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_program excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

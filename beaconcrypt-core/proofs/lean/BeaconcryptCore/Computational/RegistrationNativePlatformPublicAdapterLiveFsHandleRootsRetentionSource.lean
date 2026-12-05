-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsCurrentSource
/-! Actual one-use retention projects to the original native SDK callback using the current mathematical source root map. Replay refusal and fresh insertion retain complete native, provider, receipt, cache and platform state with the original final uniform mask. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual frontend wrapper executes the full source reference-store retention transition before its original final native mask. -/
theorem retain_reference_full_run (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    (retainReferenceH ready).run before = simulateQ coins
      ((fun result => (result.1, ((maskNativeH {before.1.1 with server := result.2}, before.1.2), before.2))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before.1.1.server) := by
  rw [retain_reference_run]
  by_cases present : before.1.1.server.consumed.contains (absBytes ready.agreement.pending.registration_id.bytes) = true
  · have repeated := RegistrationReplaySchedule.consume_replayed
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) before.1.1.server.consumed present
    simp only [StateT.run, retainedResult, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain, frontendPartH, repeated,
      withFrontendH, map_pure, simulateQ_pure]
  · have absent : before.1.1.server.consumed.contains (absBytes ready.agreement.pending.registration_id.bytes) = false :=
      Bool.eq_false_iff.mpr present
    have fresh := RegistrationReplaySchedule.consume_fresh
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) before.1.1.server.consumed absent
    simp only [StateT.run, retainedResult, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain, frontendPartH, fresh,
      withFrontendH, map_pure, simulateQ_pure]

/-- Replacing reference frontend storage restores precisely that storage under the unchanged current root map. -/
theorem native_server_render (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : NativeH n source P)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (EnvironmentH n)) :
    renderNative crypto value {before with server := after} =
      ({(renderNative crypto value before).1 with server := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore (sourceRoots crypto value before) (renderEnvironment crypto value) after},
        (renderNative crypto value before).2) := rfl

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

private theorem retained_roots (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    (retainedResult ready before).2.1.1.roots = before.1.1.roots := by
  cases raw : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready (frontendPartH before.1.1.server) <;>
    simp only [retainedResult, raw, maskNativeH]

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (pinned : PqxdhSecretInputKdf.RootOutput)

/-- The actual byte native retention callback is the restored full reference-store transition with its original final mask and platform state. -/
theorem byte_retained_source_run (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    (byteAmbient cfg (.inr (.retain
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        (sourceRoots cfg.setup.source pinned before.1.1) ready)))).run (projW cfg.setup.source pinned before) =
      (fun result => (result.1, projW cfg.setup.source pinned
        ((maskNativeH {before.1.1 with server := result.2}, before.1.2), before.2))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before.1.1.server := by
  have native : (RegistrationServerNativeSource.retain cfg.created
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        (sourceRoots cfg.setup.source pinned before.1.1) ready))
        (renderNative cfg.setup.source pinned before.1.1).1.server =
      Prod.map id (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore
        (sourceRoots cfg.setup.source pinned before.1.1) (renderEnvironment cfg.setup.source pinned)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready) before.1.1.server :=
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain
      (sourceRoots cfg.setup.source pinned before.1.1) (renderEnvironment cfg.setup.source pinned)
      ready before.1.1.server cfg.created).symm
  simp only [byteAmbient, ambientB, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformServerSdk.liftNative, StateT.run, projW, renderWord,
    RegistrationNativePlatformMldsaProgram.lift_coins, map_apply, lift_apply, Functor.map_map,
    Prod.map_def, id_eq, render_maskNativeH, native_server_render, native]

/-- Actual one-use retention projects to the literal native SDK callback at the current source root map, including replay refusal. -/
theorem retain_reference_source (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((retainReferenceH ready).run before) =
      (byteAmbient cfg (.inr (.retain
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
          (sourceRoots cfg.setup.source pinned before.1.1) ready)))).run (projW cfg.setup.source pinned before) := by
  rw [retain_reference_full_run, byte_retained_source_run]
  simp only [cells, coins_eval, Functor.map_map, Prod.map_def, id_eq]

/-- Current's actual retained callback preserves its current source map and observations while executing the literal original native retention. -/
theorem current_retained_source (index : Nat) (exposed : Bool)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((liftObservedH (retainReferenceH ready)).run before) =
      (sourceCurrent cfg index pinned exposed (.inl (.inr ready))).run (projectReference cfg.setup.source pinned before) := by
  rw [source_current_retained_run, observed_ambient_run]
  simp only [Functor.map_map]
  change _ = (fun result => (result.1, ((projectReference cfg.setup.source pinned before).1,
    ((projectReference cfg.setup.source pinned before).2.1, result.2)))) <$>
      (byteAmbient cfg (.inr (.retain
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
          (sourceRoots cfg.setup.source pinned before.2.1.1) ready)))).run (projW cfg.setup.source pinned before.2)
  rw [← retain_reference_source cfg pinned ready before.2]
  simp only [lift_observed_run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq, projectReference]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro actual supported
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset (cells cfg pinned) _ supported
  rw [retain_reference_run, mem_support_pure_iff] at raw
  subst actual
  have roots : sourceRoots cfg.setup.source pinned (retainedResult ready before.2).2.1.1 =
      sourceRoots cfg.setup.source pinned before.2.1.1 := by
    funext key
    simp only [sourceRoots, retained_roots]
  simp only [roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_full_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_full_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_server_render' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.native_server_render

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_retained_source_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_retained_source_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_retained_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_retained_source

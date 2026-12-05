-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconInstall

/-! Local Beacon phase changes remain pure detached owner updates. Physical rejection is separately the original charged advanceOwner abort followed by its current-only mask; it is not the pure RustM opening-rejection data. Complete local/observed/Word and CTX carriers remain explicit, with no caller whole-method/source/frame certificate. -/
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

private def phaseOwners (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) : RegistrationNativeBeaconFrontend.State source :=
  match owners[index]? with
  | none => owners
  | some current => owners.set index {current with phase}

/-- The original local phase update changes only the actual present owner at its index and retains every other state coordinate. -/
noncomputable def phaseBase (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    InitialOpening.BeaconM n source P KemSK Unit := fun owners environment before =>
  pure ((((), phaseOwners index phase owners), environment), before)

/-- Exact pure local phase source restoration retains the full original local/observed/Word state and complete unchanged CTX. -/
theorem phase_base_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((phaseBase index phase).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPhaseH index phase).run owners).run
            (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  rfl

/-- Physical rejection forwards the literal original aborted-owner effect once, retaining its reached Word and every detached local/observed field. -/
noncomputable def rejectedBase {A : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A) :
    InitialOpening.BeaconM n source P KemSK A := fun owners environment before =>
  (fun result => (((reply, owners), environment), (before.1, result.2))) <$>
    (World.maskedQueries (.inr (.advanceOwner owner.worldOwner .aborted))).run before.2

private theorem control_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem control_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem control_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (post : A → B) (work : StateT S m A) (before : S) :
    (post <$> work) before = (fun result => (post result.1, result.2)) <$> work before := by
  change (post <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem control_lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simp only [StateT.lift, bind_pure_comp]

private theorem rejected_ast {A : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply :
      RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A).run owners).run environment) =
      (fun _ => ((reply, owners), environment)) <$>
        (RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl (.inr (.advanceOwner owner.worldOwner .aborted))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected,
    RegistrationNativeBeaconFrontend.abort, RegistrationNativeBeaconFrontend.effect, seqRight_eq_bind,
    StateT.run, control_bind_apply, control_pure_apply, bind_pure_comp,
    control_map_apply, control_lift_apply, Functor.map_map]
  rfl

private theorem control_restrict_world_map {A : Type}
    (query : (EnvEffects n).Domain) (post : (EnvEffects n).Range query → A)
    (quiet : (post <$> (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl query)) :
      OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) _)).AllQueriesSatisfy
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
      (post <$> (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl query)) :
        OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) _)) quiet =
      post <$> (liftM ((EnvEffects n).query query) : OracleComp (EnvEffects n) _) := by
  simp only [← bind_pure_comp]
  rfl

private theorem native_rejected_run {A : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH owner reply).run owners).run environment).run before) =
      (fun result => (((reply, owners), environment), (before.1, result.2))) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH
              (.inr (.advanceOwner owner.worldOwner .aborted))))).run before.2 := by
  have actual := rejected_ast (n := n) (KemSK := KemSK) owner reply owners environment
  dsimp only [StateT.run] at actual
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH, StateT.run, actual]
  simp only [OracleComp.liftM_map]
  erw [control_restrict_world_map]
  simp only [simulateQ_map, simulateQ_spec_query, control_map_apply,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH, Functor.map_map]
  rfl

private def controlMaskWord (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def controlMaskSourceWord
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

private theorem control_mask_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (controlMaskWord before) = controlMaskSourceWord (projectState key cache before) := rfl

private theorem rejected_word_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (owner : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((World.maskedQueries (.inr (.advanceOwner owner .aborted))).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH
                (.inr (.advanceOwner owner .aborted))))).run (projectState key ctx.2.cache before)) := by
  have law := effects_word_source decode ctxCrypto key crypto world stop direction ordinal
    (.inr (.advanceOwner owner .aborted)) before ctx held
  have mapped := congrArg (fun actual =>
    (fun result => ((result.1.1, controlMaskSourceWord result.1.2), result.2)) <$> actual) law
  simp only [afterEffect, afterCapability, Functor.map_map] at mapped
  simp only [World.maskedQueries, World.queries, finishNative,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH,
    StateT.run, simulateQ_map, control_map_apply, Functor.map_map]
  change ((fun result => ((result.1.1,
    projectState key result.2.2.cache (controlMaskWord result.1.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((worldWork (effects (.inr (.advanceOwner owner .aborted)))).run before))).run ctx) = _
  simpa only [control_mask_source, controlMaskSourceWord, StateT.run] using mapped

/-- The original physical abort is interpreted once at the actual current Word, retaining all detached local fields and complete reached CTX. -/
theorem rejected_base_run {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((rejectedBase owner reply).run owners).run environment).run before))).run ctx =
      (fun result => ((((reply, owners), environment), (before.1, result.1.2)), result.2)) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((World.maskedQueries (.inr (.advanceOwner owner.worldOwner .aborted))).run before.2))).run ctx := by
  simp only [rejectedBase, StateT.run, simulateQ_map]
  exact StateT.run_map _ _ _

/-- Actual physical rejection restores complete native local, observed and Word state together with unchanged full CTX, using only the local incoming prefix. -/
theorem rejected_base_source {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((rejectedBase owner reply).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH owner reply).run owners).run
            (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  have lower := rejected_word_source decode ctxCrypto key crypto world stop direction ordinal
    owner.worldOwner before.2 ctx held
  have mapped := congrArg (fun work => (fun result =>
    ((((reply, owners), projectEnv key result.2.2.cache environment), (before.1, result.1.2)), result.2)) <$> work) lower
  rw [rejected_base_run, native_rejected_run]
  simpa only [simulateQ_map, Functor.map_map] using mapped

private theorem advance_pure (owner : Nat) (before : RecordState n) :
    ∃ (reply : Bool) (after : RecordState n),
      (effects (.inr (.advanceOwner owner .aborted))).run before = pure (reply, after) ∧
        after.primitive.2 = before.primitive.2 := by
  dsimp only [effects, StateT.run, capability]
  split
  · split
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

private theorem rejected_word_frame
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (owner : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((World.maskedQueries (.inr (.advanceOwner owner .aborted))).run before))).run ctx)) :
    result.2 = ctx ∧ result.1.2.1.1.server.world.world.primitive.2 = before.1.1.server.world.world.primitive.2 := by
  obtain ⟨reply, after, actual, cut⟩ := advance_pure owner before.1.1.server.world.world
  have normal : (World.maskedQueries (.inr (.advanceOwner owner .aborted))).run before =
      pure (reply, controlMaskWord (replaceRecord after before)) := by
    have worldRun := world_work_run (effects (.inr (.advanceOwner owner .aborted))) before
    dsimp only [StateT.run] at worldRun actual
    simp only [World.maskedQueries, World.queries, finishNative, StateT.run, worldRun, actual, map_pure]
    rfl
  simp only [normal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨rfl, cut⟩

/-- Actual physical rejection derives the full reached prefix and preserves detached marker locality at its internally unchanged ROM cut. -/
theorem rejected_base_prefix {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((rejectedBase owner reply).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [rejected_base_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have lower : (raw.1.1, (raw.1.2, raw.2)) ∈ support
      ((interpret decode ctxCrypto key crypto world stop direction ordinal World.maskedQueries
        (.inr (.advanceOwner owner.worldOwner .aborted))).run (before.2, ctx)) := by
    rw [interpret_query_run, support_map]
    exact ⟨raw, reached, rfl⟩
  have post := World.masked_query_prefix decode ctxCrypto key crypto world stop direction ordinal
    (.inr (.advanceOwner owner.worldOwner .aborted)) before.2 ctx held _ lower
  have frame := rejected_word_frame decode ctxCrypto key crypto world stop direction ordinal
    owner.worldOwner before.2 ctx raw reached
  refine ⟨post, ?_⟩
  change Cache.SourceLocal key raw.1.2.1.1.server.world.world.primitive.2 environment.recordRequests
  rw [frame.2]
  exact localMarkers

/-- The actual pure local phase change preserves the full incoming prefix and detached markers without any World query, charge or mask. -/
theorem phase_base_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((Unit × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((phaseBase index phase).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  simp only [phaseBase, StateT.run, simulateQ_pure, control_pure_apply,
    support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨held, localMarkers⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phaseBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phaseBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phase_base_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phase_base_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phase_base_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phase_base_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phaseBase includes [
  List.set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phaseBase excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
  BeaconcryptCore.Computational.PqxdhRecordLiftInterface.Capability.advanceOwner]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phase_base_prefix excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries]

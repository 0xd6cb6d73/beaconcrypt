-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconPost

/-! Beacon preparation authenticates with the literal public hash and pure signature-verification callbacks. The hash keeps its original charge and current-only mask while every detached field remains present; previously recorded source-only markers are preserved at the actual grown cache cut. Source comparisons retain the complete native marginal and erase final CTX only there; supported prefixes retain the complete changing state. No selected material, freshness test or caller authentication certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- Actual authentication hashes once through the original masked World callback and otherwise uses the unchanged pure signature checks. -/
noncomputable def authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) :
    QueryImpl RegistrationAuthenticationExecutor.Spec (InitialOpening.BeaconM n source P KemSK)
  | .hash request => fun owners environment before =>
      (fun result => (((core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1), owners), environment),
        (before.1, result.2))) <$>
          (World.maskedQueries (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))).run before.2
  | .mldsa request => pure (RegistrationAuthenticationShared.verifyMldsa source.verify request)
  | .ed25519 request => pure (RegistrationAuthenticationShared.verifyEd25519 setup.source.crypto request)

private theorem authentication_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (post : A → B) (work : StateT S m A) (before : S) :
    (post <$> work) before = (fun result => (post result.1, result.2)) <$> work before := by
  change (post <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem authentication_lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simp only [StateT.lift, bind_pure_comp]

private theorem authentication_hash_ast (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (request : registration.HashRequest) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) :
    (((RegistrationNativeBeaconFrontend.authentication (n := n) setup source (.hash request)).run owners).run environment) =
      (fun digest => ((core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest), owners), environment)) <$>
        (RegistrationNativeBeaconFrontend.Trusted n KemSK).query
          (.inl (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))) := by
  simp only [RegistrationNativeBeaconFrontend.authentication, RegistrationNativeBeaconFrontend.hash,
    RegistrationNativeBeaconFrontend.effect, StateT.run, bind_pure_comp,
    authentication_map_apply, authentication_lift_apply, Functor.map_map]
  rfl

private def authenticationMask (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def authenticationCharged (bytes : Pqxdh.Bytes) (before : State n source P KemSK) : State n source P KemSK :=
  replaceRecord (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world) before

private theorem authentication_hash_word_run (bytes : Pqxdh.Bytes) (before : State n source P KemSK) :
    (World.queries (.inr (.hash bytes))).run before =
      (hashWord bytes).run (authenticationCharged bytes before) := by
  rw [World.queries, world_work_run, hashWord, world_work_run]
  rfl

private theorem authentication_masked_hash_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((World.maskedQueries (.inr (.hash bytes))).run before))).run ctx =
      (fun result => ((result.1, authenticationMask
        (replaceRecord (afterPublicHash bytes (authenticationCharged bytes before).1.1.server.world.world)
          (authenticationCharged bytes before))), (ctx.1, Known.afterHash bytes ctx.2 result.2))) <$>
            (ctxRandomOracle ((), bytes)).run ctx.2.cache := by
  have raw := authentication_hash_word_run bytes before
  dsimp only [StateT.run] at raw
  simp only [World.maskedQueries, finishNative, StateT.run, raw, simulateQ_map,
    authentication_map_apply]
  have hashed := Component.hash_word_run decode ctxCrypto key crypto world stop direction ordinal
    bytes (authenticationCharged bytes before) ctx
  dsimp only [StateT.run] at hashed
  rw [hashed]
  simp only [Functor.map_map]
  rfl

private theorem authentication_hash_frame
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (CtxDigest × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((World.maskedQueries (.inr (.hash bytes))).run before))).run ctx)) :
    ctx.2.cache ≤ result.2.2.cache ∧
      Cache.Below key before.1.1.server.world.world.primitive.2 result.1.2.1.1.server.world.world.primitive.2 := by
  rw [authentication_masked_hash_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact ⟨(MldsaSharedAuthentication.query_cached bytes ctx.2.cache raw reached).1,
    Cache.below_touch key before.1.1.server.world.world.primitive.2 (fun _ => ((), bytes))⟩

private theorem authentication_hash_env
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (environment : Env)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.2.cache)
    (localMarkers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (CtxDigest × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((World.maskedQueries (.inr (.hash bytes))).run before))).run ctx)) :
    projectEnv key result.2.2.cache environment = projectEnv key ctx.2.cache environment ∧
      Cache.SourceLocal key result.1.2.1.1.server.world.world.primitive.2 environment.recordRequests := by
  have frame := authentication_hash_frame decode ctxCrypto key crypto world stop direction ordinal
    bytes before ctx result supported
  refine ⟨?_, Cache.local_mono key _ _ environment.recordRequests frame.2 localMarkers⟩
  unfold projectEnv
  rw [Cache.local_extension key before.1.1.server.world.world.primitive.2 environment.recordRequests
    ctx.2.cache result.2.2.cache domain frame.1 localMarkers]

/-- The literal original observed authentication supplies its actual World-only syntax proof internally. -/
noncomputable def nativeAuthentication (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.BM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RegistrationAuthenticationExecutor.Spec.Range query) :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH
    (RegistrationNativeBeaconFrontend.authentication setup source query)
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet setup query)

private theorem authentication_restrict_map {A : Type}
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

private theorem native_authentication_hash_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (request : registration.HashRequest) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((nativeAuthentication setup (.hash request)).run owners).run environment).run before) =
      (fun result => (((core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1), owners), environment),
        (before.1, result.2))) <$>
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH
                (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))))).run before.2 := by
  have actual := authentication_hash_ast (n := n) setup request owners environment
  dsimp only [StateT.run] at actual
  simp only [nativeAuthentication, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH,
    StateT.run, actual]
  simp only [OracleComp.liftM_map]
  erw [authentication_restrict_map]
  simp only [simulateQ_map, simulateQ_spec_query, authentication_map_apply,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH, Functor.map_map]
  rfl

/-- Every actual authentication callback restores the complete original native marginal, deriving detached marker transport from the same supported hash internally. -/
theorem authentication_query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((authentication setup query).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((((nativeAuthentication setup query).run owners).run (projectEnv key ctx.2.cache environment)).run
          (before.1, projectState key ctx.2.cache before.2)) := by
  cases query with
  | mldsa request => rfl
  | ed25519 request => rfl
  | hash request =>
      rw [native_authentication_hash_run]
      simp only [authentication, StateT.run, simulateQ_map, authentication_map_apply, Functor.map_map]
      let work := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((World.maskedQueries (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))).run
            before.2))).run ctx
      have lower := World.masked_program_source decode ctxCrypto key crypto world stop direction ordinal
        (liftM ((EnvEffects n).query (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))) :
          OracleComp (EnvEffects n) CtxDigest) before.2 ctx held
      simp only [simulateQ_spec_query] at lower
      have projected := congrArg (fun actual => (fun result =>
        (((core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1), owners),
          projectEnv key ctx.2.cache environment), (before.1, result.2))) <$> actual) lower
      calc
        _ = (fun result => (((core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1.1), owners),
          projectEnv key ctx.2.cache environment), (before.1, projectState key result.2.2.cache result.1.2))) <$> work := by
          rw [← bind_pure_comp, ← bind_pure_comp]
          apply OracleComp.bind_congr_of_forall_mem_support
          intro actual supported
          have frame := authentication_hash_env decode ctxCrypto key crypto world stop direction ordinal
            (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request) before.2 ctx environment held.1 localMarkers actual supported
          rw [frame.1]
        _ = _ := by
          simp only [Functor.map_map, World.maskedNativeQueries, World.nativeQueries, StateT.run] at projected
          erw [projected]
          rfl

/-- Actual authentication queries preserve the complete supported prefix and detached marker locality, deriving every hash-growth fact internally. -/
theorem authentication_query_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : ((((RegistrationAuthenticationExecutor.Spec.Range query) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((authentication setup query).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  cases query with
  | mldsa request =>
      simp only [authentication, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | ed25519 request =>
      simp only [authentication, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | hash request =>
      simp only [authentication, StateT.run, simulateQ_map, authentication_map_apply,
        support_map] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      have lower : (raw.1.1, (raw.1.2, raw.2)) ∈ support
          ((interpret decode ctxCrypto key crypto world stop direction ordinal World.maskedQueries
            (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))).run (before.2, ctx)) := by
        rw [interpret_query_run, support_map]
        exact ⟨raw, reached, rfl⟩
      exact ⟨World.masked_query_prefix decode ctxCrypto key crypto world stop direction ordinal
          (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))) before.2 ctx held _ lower,
        (authentication_hash_env decode ctxCrypto key crypto world stop direction ordinal
          (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request) before.2 ctx environment held.1 localMarkers raw reached).2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.nativeAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.nativeAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.verifyMldsa,
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.verifyEd25519]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.nativeAuthentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.nativeAuthentication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendObservedH,
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.authentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_program_source,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_extension,
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_mono]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_prefix includes [
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.authentication_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_touch]

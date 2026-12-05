-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler
/-! Public source continuations retain their original native signing receipts and platform state beside the shared CTX cache. Restricted World work sees only its own state and that cache; selected component histories remain private instrumentation. This comparison does not replace native signing randomness with external randomness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource
open PqxdhRecordLiftInterface (EnvEffects)
open CtxRomAuth
open AdaptiveCtxDynamicKnownKeys (SourceState)
variable {n : Nat} {W A : Type}

abbrev Stage := RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec
abbrev Effects := RegistrationNativePlatformEffectCompiler.Spec

def project (before : W × SourceState) : W × CtxRO.QueryCache := (before.1, before.2.cache)

noncomputable def worldLift
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) :
    QueryImpl (EnvEffects n) (StateT (W × SourceState) ProbComp) := fun query before =>
  (fun result => (result.1, result.2.1, { before.2 with cache := result.2.2 })) <$>
    (world query).run (project before)

noncomputable def ctxLift (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT (W × SourceState) ProbComp) := fun query before =>
  (fun result => (result.1, before.1, result.2)) <$>
    (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key query).run before.2

noncomputable def implementation
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey) :
    QueryImpl (Stage n) (StateT (W × SourceState) ProbComp)
  | .inl query => worldLift world query
  | .inr query => ctxLift decode crypto key query

noncomputable def realEffects
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) :
    QueryImpl (Effects n) (StateT (W × CtxRO.QueryCache) ProbComp)
  | .inl (.inr (.hash bytes)) => RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash ((), bytes)
  | .inl query => world query
  | .inr coin => StateT.lift (unifSpec.query coin : ProbComp _)

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (monadLift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

/-- Every public source effect preserves its actual reply, World state and cache after erasing only private CTX instrumentation. -/
theorem query_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (query : (Effects n).Domain) (before : W × SourceState) :
    Prod.map id project <$>
      (simulateQ (implementation world decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query)).run before =
      (realEffects world query).run (project before) := by
  rcases query with (native | other) | coin
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      simulateQ_spec_query, implementation, worldLift, realEffects, StateT.run, Functor.map_map, Prod.map, id_eq, project]
    exact id_map _
  · cases other with
    | hash bytes =>
      simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
        PqxdhServerAuthCtxAmbient.hash, implementation, ctxLift,
        AdaptiveCtxDynamicKnownKeys.sourceImpl, AdaptiveCtxSharedModes.localImpl,
        AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.hashImpl,
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash,
        StateT.run, map_apply, realEffects, project, Prod.map]
    | peerPresent _ | ownerPresent _ | appendOwner _ _ _ | advanceOwner _ _ | installServer _ _ _ | installBeacon _ _ _ =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        simulateQ_spec_query, implementation, worldLift, realEffects, StateT.run, Functor.map_map, Prod.map, id_eq, project]
      exact id_map _
  · simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      PqxdhServerAuthCtxAmbient.coin, implementation, ctxLift,
      AdaptiveCtxDynamicKnownKeys.sourceImpl, AdaptiveCtxSharedModes.localImpl,
      AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.hashImpl,
      StateT.run, lift_apply, StateT.lift, map_apply, realEffects, project, Prod.map]

/-- Arbitrary adaptive source continuations, including signing and late encoding failures, preserve every source receipt and platform coordinate carried in their result. -/
theorem program_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (work : OracleComp (Effects n) A) (before : W × SourceState) :
    Prod.map id project <$>
      (simulateQ (implementation world decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects work)).run before =
      (simulateQ (realEffects world) work).run (project before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ project
    (query_source world decode crypto key) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.program_source

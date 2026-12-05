-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! Stage-origin CTX calls and restricted native World effects use one shared cache and retain the actual source effect ledger. Native uniform and primitive-kind counters are the existing explicit projection; protocol state, native signing receipts and platform state remain operational. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure (chargeCtx)
variable {n : Nat} {A : Type}

abbrev World (n : Nat) := RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n
abbrev State (n : Nat) := World n × SourceState
abbrev View (n : Nat) := World n × CtxRO.QueryCache

def project (before : State n) : View n := (before.1, before.2.cache)

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The actual source World callback with only the named native/uniform counter projection. -/
noncomputable def world : QueryImpl (EnvEffects n) (StateT (View n) ProbComp) := fun query before =>
  (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
    (PqxdhRecordLiftWorld.effects query).run (restore before.1 before.2)

noncomputable def ctx (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT (State n) ProbComp) := fun query before =>
  (fun result => (result.1, (chargeCtx query result.1 before.1, result.2))) <$>
    (sourceImpl true decode crypto key query).run before.2

noncomputable def implementation (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (State n) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift world query
  | .inr query => ctx decode crypto key query

noncomputable def realEffects : QueryImpl (RegistrationNativePlatformEffectCompiler.Spec n) (StateT (View n) ProbComp)
  | .inl query => world query
  | .inr coin => world (.inl coin)

/-- The projected source World is derived from its actual ordinary effect compiler on the same source cache; its public-effect ledger is retained. -/
theorem world_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (EnvEffects n).Domain) (before : State n) :
    (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query).run before.1)).run before.2 =
      (world query).run (project before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects_source crypto key decode query
    (restore before.1 before.2.cache) before.2
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore] at actual
  exact actual

/-- Every public continuation effect has its original World charge exactly once, including native signing coins, external coins and public hashes. -/
theorem query_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query)).run before =
      (realEffects query).run (project before) := by
  rcases query with (native | other) | coin
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      simulateQ_spec_query, implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
      StateT.run, realEffects, Functor.map_map, Prod.map, id_eq, project,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project]
    exact id_map _
  · cases other with
    | hash bytes =>
      have actual := world_source decode crypto key (.inr (.hash bytes)) before
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
        PqxdhServerAuthCtxAmbient.hash, simulateQ_spec_query, implementation, ctx,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.chargeEffect,
        chargeCtx, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.charge,
        PqxdhRecordLiftInterface.effectKind, StateT.run,
        bind_pure_comp, simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq, realEffects, project] at actual ⊢
      convert actual using 1
      rfl
    | peerPresent _ | ownerPresent _ | appendOwner _ _ _ | advanceOwner _ _ | installServer _ _ _ | installBeacon _ _ _ =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        simulateQ_spec_query, implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
        StateT.run, realEffects, Functor.map_map, Prod.map, id_eq, project,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project]
      exact id_map _
  · have actual := world_source decode crypto key (.inl coin) before
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      PqxdhServerAuthCtxAmbient.coin, simulateQ_spec_query, implementation, ctx,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.chargeEffect,
      chargeCtx, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.charge,
      PqxdhRecordLiftInterface.effectKind, StateT.run,
      bind_pure_comp, simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq, realEffects, project] at actual ⊢
    convert actual using 1
    rfl

/-- The whole adaptive public source continuation retains its actual World ledger, cache and source results; native signing receipts and platform coordinates carried in those results remain intact. -/
theorem program_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) A) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects work)).run before =
      (simulateQ realEffects work).run (project before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ project (query_source decode crypto key) work before

def actualView (before : PqxdhRecordLiftWorld.State n) : View n := (erase before, before.primitive.2)

/-- The actual source World callback starts at arbitrary native counters; the retained source protocol state, ledger and cache determine the same projected execution internally. -/
theorem world_actual (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (EnvEffects n).Domain) (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    Prod.map id actualView <$> (PqxdhRecordLiftWorld.effects query).run before =
      (world query).run (actualView before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects_source crypto key decode query before component
  exact actual.symm.trans (world_source decode crypto key query
    (erase before, { component with cache := before.primitive.2 }))

/-- The same source counter projection composes through every adaptive native installation, abort and refused owner-phase continuation. -/
theorem world_program_actual (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (EnvEffects n) A) (before : PqxdhRecordLiftWorld.State n) (component : SourceState) :
    Prod.map id actualView <$> (simulateQ PqxdhRecordLiftWorld.effects work).run before =
      (simulateQ world work).run (actualView before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ actualView
    (fun query prior => world_actual decode crypto key query prior component) work before

variable {P : Type}

def publicProject (before : RegistrationNativePlatformBoundCompiler.PublicState P × State n) :
    RegistrationNativePlatformBoundCompiler.PublicState P × View n := (before.1, project before.2)

/-- The complete lowered native publication retains its receipt list, platform coordinate, source World ledger and common cache. -/
theorem lower_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT (RegistrationNativePlatformBoundCompiler.PublicState P)
      (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × State n) :
    Prod.map id publicProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate realEffects work).run (publicProject before) := by
  have actual := program_source decode crypto key (work.run before.1) before.2
  have mapped := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) actual
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower, StateT.run,
    Functor.map_map, Prod.map, id_eq, publicProject] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_program_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_program_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.lower_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.lower_source

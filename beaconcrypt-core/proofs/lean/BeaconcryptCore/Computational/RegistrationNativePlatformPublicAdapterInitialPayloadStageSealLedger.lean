-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger
/-! A fresh initial selected seal is the actual functional AEAD and one original World commitment hash. Every source allocator and writer coin remains an external effect with its original charge; no probability equality is used to infer a query count. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (World State View project world ctx realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure (charge chargeCtx)
variable {n : Nat} {A P : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- A literal source commitment hash changes exactly its shared cache and original hash charge. -/
theorem world_hash (bytes : Pqxdh.Bytes) (before : View n) :
    (world (.inr (.hash bytes))).run before =
      (fun result => (result.1, (charge .hash before.1, result.2))) <$>
        (ctxRandomOracle ((), bytes)).run before.2 := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.hash_world bytes (restore before.1 before.2)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore] at actual
  exact actual

def hash : QueryImpl CtxRO (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) :=
  fun query => (RegistrationNativePlatformEffectCompiler.Spec n).query (.inl (.inr (.hash query.2)))

def localSeal (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) :
    OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) (Option CtxRomRecord) :=
  some <$> simulateQ hash (ctxSeal crypto key input)

/-- The free source-local seal retains its single actual commitment hash before every later writer outcome. -/
theorem local_seal (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) (before : View n) :
    (simulateQ realEffects (localSeal crypto key input)).run before =
      (fun result => (some result.1, (charge .hash before.1, result.2))) <$>
        (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.2 := by
  simp only [localSeal, ctxSeal, simulateQ_map, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    hash, realEffects, StateT.run_map, StateT.run_bind, StateT.run_pure]
  rw [world_hash]
  simp only [bind_map_left, map_bind, map_pure]

private theorem after_cache (before : SourceState) (input : CtxSealInput) (record : CtxRomRecord) (cache : CtxRO.QueryCache) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input record cache).cache = cache := rfl

/-- The charged selected leaf and literal source-local seal agree on the same World/cache at an unused nonce. -/
theorem selected_seal (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : State n) (fresh : input.nonce ∉ before.2.selected.1.usedNonces) :
    Prod.map id project <$>
      (simulateQ (ctx decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input)).run before =
      (simulateQ realEffects (localSeal crypto key input)).run (project before) := by
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh decode crypto key input before.2 fresh
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query, StateT.run] at selected
  rw [local_seal]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query,
    ctx, StateT.run, selected, Functor.map_map, Prod.map, id_eq, project,
    chargeCtx, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
    Option.isSome_some, ite_true, after_cache, bind_pure_comp]

/-- Original external coin work retains its full component state, not only its cache projection. -/
theorem coin_full (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (coin : unifSpec.Domain) (before : State n) :
    (simulateQ (ctx decode crypto key) (PqxdhServerAuthCtxAmbient.coin coin)).run before =
      (fun result => (result.1, (result.2.1, { before.2 with cache := result.2.2 }))) <$>
        (realEffects (.inr coin)).run (project before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.query_source
    decode crypto key (.inr coin) before
  have restored := congrArg (Functor.map (fun result => (result.1, (result.2.1, { before.2 with cache := result.2.2 })))) actual
  have source := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins crypto key decode
    (unifSpec.query coin : ProbComp _) before.2
  simp only [simulateQ_spec_query, PqxdhServerAuthCtxAmbient.coin, StateT.run] at source
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
    PqxdhServerAuthCtxAmbient.coin, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation,
    ctx, StateT.run, source, Functor.map_map, Prod.map, id_eq, project,
    chargeCtx, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest] at restored ⊢
  exact restored

/-- Complete adaptive external work retains every component history while forwarding its original queries into the original charged source coin branch. -/
theorem coins_full (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : ProbComp A) (before : State n) :
    (simulateQ (ctx decode crypto key) (simulateQ PqxdhServerAuthCtxAmbient.coin work)).run before =
      (fun result => (result.1, (result.2.1, { before.2 with cache := result.2.2 }))) <$>
        (simulateQ realEffects (simulateQ RegistrationNativePlatformEffectCompiler.publicCoin work)).run (project before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformEffectCompiler.publicCoin,
      StateT.run_bind, map_bind]
    rw [coin_full, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 (result.2.1, { before.2 with cache := result.2.2 })

/-- Forgetting only component histories retains the complete original coin bill, reached World and cache for arbitrary adaptive source work. -/
theorem coins_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : ProbComp A) (before : State n) :
    Prod.map id project <$>
      (simulateQ (ctx decode crypto key) (simulateQ PqxdhServerAuthCtxAmbient.coin work)).run before =
      (simulateQ realEffects (simulateQ RegistrationNativePlatformEffectCompiler.publicCoin work)).run (project before) := by
  rw [coins_full]
  simp only [Functor.map_map, Prod.map, id_eq, project]
  exact id_map _

noncomputable def external (work : StateT P ProbComp A) : StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) A :=
  fun before => simulateQ PqxdhServerAuthCtxAmbient.coin (work.run before)

def publicProject (before : P × State n) : P × View n := (before.1, project before.2)

/-- An actual stateful allocator or writer retains its source platform result, full private histories and original World coin effects. -/
theorem external_full (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT P ProbComp A) (before : P × State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate (ctx decode crypto key)
      (external work)).run before =
      (fun result => (result.1, (result.2.1, (result.2.2.1, { before.2.2 with cache := result.2.2.2 })))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate realEffects
          (RegistrationNativePlatformEffectCompiler.compile work)).run (publicProject before) := by
  have actual := coins_full decode crypto key (work.run before.1) before.2
  have mapped := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) actual
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
    external, RegistrationNativePlatformEffectCompiler.compile, StateT.run, Functor.map_map, publicProject] using mapped

/-- The platform/cache/World projection of the same source call keeps every actual failure and query bill. -/
theorem external_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT P ProbComp A) (before : P × State n) :
    Prod.map id publicProject <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate (ctx decode crypto key)
        (external work)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate realEffects
        (RegistrationNativePlatformEffectCompiler.compile work)).run (publicProject before) := by
  rw [external_full]
  simp only [Functor.map_map, Prod.map, id_eq, publicProject, project]
  exact id_map _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.world_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.world_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.local_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.local_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.selected_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.selected_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.coin_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.coin_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.coins_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.coins_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.coins_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.coins_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.external_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.external_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.external_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.external_source

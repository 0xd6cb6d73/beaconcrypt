-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! The executable World lowering and local charged Stage source share all operational component history. Only selected public-input instrumentation differs. This module preserves nonce use, successful seals, raw/private attempts, replay dictionary, known histories, actual World effect ledger and common cache while deriving the concrete closure relation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open PqxdhRecordLiftInterface (EnvEffects CapabilitySpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (World State View world project)
variable {n : Nat} {A : Type}

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

def erase (before : State n) : State n :=
  (before.1, RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2)

def rebuild (before : SourceState) (view : View n) : State n :=
  (view.1, { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before with cache := view.2 })

noncomputable def effect (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (EnvEffects n) (StateT (State n) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (sourceImpl true decode crypto key)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query).run before.1)).run before.2

private theorem capability_nonhash_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (CapabilitySpec n).Domain) (allowed : RegistrationNativePlatformCtxCacheFrame.NonHash query)
    (before : State n) :
    (fun result => (result.1.1, (result.1.2, RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase result.2))) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run before.1)).run before.2 =
    (fun result => (result.1.1, (result.1.2,
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2 with cache := result.2.cache }))) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run before.1)).run before.2 := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability_nonhash crypto key decode query allowed
    (restore before.1 before.2.cache) before.2
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore] at actual
  rw [actual]
  simp only [Functor.map_map]
  rfl

/-- Restricted World capabilities may change the shared cache and selected public-input list, while preserving every other component coordinate. -/
theorem capability_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (CapabilitySpec n).Domain) (before : State n) :
    (fun result => (result.1.1, (result.1.2, RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase result.2))) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run before.1)).run before.2 =
    (fun result => (result.1.1, (result.1.2,
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2 with cache := result.2.cache }))) <$>
      (simulateQ (sourceImpl true decode crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run before.1)).run before.2 := by
  cases query with
  | hash bytes =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.hash_source crypto key decode bytes before.2
    dsimp only [StateT.run] at actual
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
      simulateQ_bind, simulateQ_pure, bind_apply, pure_apply]
    rw [actual]
    simp only [bind_pure_comp, Functor.map_map,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
      AdaptiveCtxSharedModes.replaceEntryPublic]
  | peerPresent _ | ownerPresent _ | appendOwner _ _ _ | advanceOwner _ _ | installServer _ _ _ | installBeacon _ _ _ =>
    exact capability_nonhash_frame decode crypto key _ (by trivial) before

/-- Every original public effect retains complete operational component state beside its actual World effect charge. -/
theorem effect_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (EnvEffects n).Domain) (before : State n) :
    Prod.map id erase <$> (effect decode crypto key query).run before =
      (fun result => (result.1, rebuild before.2 (project result.2))) <$>
        (effect decode crypto key query).run before := by
  cases query with
  | inl coin =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins crypto key decode
      (unifSpec.query coin : ProbComp _) before.2
    dsimp only [StateT.run] at actual
    simp only [effect, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      simulateQ_bind, simulateQ_pure, bind_apply, pure_apply, Functor.map_map]
    rw [actual]
    simp only [bind_pure_comp, Functor.map_map, Prod.map, id_eq, erase, rebuild, project]
    rfl
  | inr query =>
    have actual := capability_frame decode crypto key query
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.chargeEffect (.inr query) before.1, before.2)
    simp only [effect, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      Functor.map_map, Prod.map, id_eq, erase, rebuild, project] at actual ⊢
    convert actual using 1 <;> rfl

/-- The actual compiled World effect and original local Stage effect have the same complete component state after clearing only public-input instrumentation. -/
theorem effect_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (EnvEffects n).Domain) (before : State n) :
    Prod.map id erase <$> (effect decode crypto key query).run before =
      Prod.map id erase <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift world query).run before := by
  rw [effect_frame]
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world_source decode crypto key query before
  have mapped := congrArg (Functor.map (fun result => (result.1, rebuild before.2 result.2))) actual
  simpa only [effect, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
    StateT.run, Functor.map_map, Prod.map, id_eq, erase, rebuild, project,
    RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project] using mapped

noncomputable def implementation (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (State n) ProbComp)
  | .inl query => effect decode crypto key query
  | .inr query => RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.ctx decode crypto key query

/-- The literal local Stage interpreter itself respects the same public-input-only history quotient. -/
theorem ledger_query (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain) (before : State n) :
    Prod.map id erase <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key query).run before =
    Prod.map id erase <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key query).run (erase before) := by
  cases query with
  | inl native =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift, StateT.run,
      Functor.map_map, Prod.map, id_eq, erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
    rfl
  | inr request =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.query true decode crypto key request before.2
    have observed := congrArg (Functor.map (fun result => (result.1,
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx request result.1 before.1, result.2)))) actual
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.ctx, StateT.run,
      Functor.map_map, Prod.map, id_eq, erase] using observed

/-- Actual compiled World effects and Stage CTX requests share the complete retained operational history, allowing exactly the documented selected public-input instrumentation difference. -/
theorem query_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain) (before : State n) :
    Prod.map id erase <$> (implementation decode crypto key query).run before =
    Prod.map id erase <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key query).run (erase before) := by
  cases query with
  | inl native => exact (effect_source decode crypto key native before).trans (ledger_query decode crypto key (.inl native) before)
  | inr request => exact ledger_query decode crypto key (.inr request) before

noncomputable def quotient (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (State n) ProbComp) := fun query before =>
  Prod.map id erase <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key query).run before

/-- The literal Stage source program may normalize instrumentation after every request without changing any retained history or native outcome. -/
theorem ledger_program (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key) work).run before =
      (simulateQ (quotient decode crypto key) work).run (erase before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ erase (ledger_query decode crypto key) work before

/-- The complete adaptive Stage program agrees with the literal local source interpreter modulo only selected public-input instrumentation. -/
theorem program_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A) (before : State n) :
    Prod.map id erase <$> (simulateQ (implementation decode crypto key) work).run before =
    Prod.map id erase <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key) work).run before := by
  have actual := map_run_simulateQ_eq_of_query_map_eq (implementation decode crypto key) (quotient decode crypto key)
    erase (query_source decode crypto key) work before
  exact actual.trans (ledger_program decode crypto key work before).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.capability_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.capability_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.effect_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.effect_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.effect_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.effect_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.ledger_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.ledger_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.ledger_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.ledger_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.program_source

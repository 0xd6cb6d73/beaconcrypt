-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger
/-! Actual restricted native source effects keep the complete operational source journal. Only the selected public-input instrumentation is normalized; the original World ledger, cache, native receipts and platform values remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View project world ctx realEffects implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase rebuild)
variable {n : Nat} {A P : Type}

noncomputable def source : QueryImpl (RegistrationNativePlatformEffectCompiler.Spec n) (StateT (State n) ProbComp) :=
  fun query before => (fun result => (result.1, rebuild before.2 result.2)) <$>
    (realEffects query).run (project before)

/-- Actual native continuation effects preserve all operational journal fields and the exact original World/cache execution, modulo only selected public-input instrumentation. -/
theorem query_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects query)).run before =
      (source query).run (erase before) := by
  rcases query with (native | capability) | coin
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      simulateQ_spec_query, implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
      StateT.run, source, realEffects, Functor.map_map, Prod.map, id_eq, erase, rebuild, project,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
    rfl
  · cases capability with
    | hash bytes =>
      have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.hash_source crypto key decode bytes before.2
      simp only [PqxdhServerAuthCtxAmbient.hash, simulateQ_spec_query, StateT.run] at actual
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
        PqxdhServerAuthCtxAmbient.hash, simulateQ_spec_query, implementation, ctx, StateT.run, actual,
        source, realEffects,
        Functor.map_map, Prod.map, id_eq, erase, rebuild, project,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
        RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
        AdaptiveCtxSharedModes.replaceEntryPublic]
      have hashed := RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.world_hash bytes (project before)
      dsimp only [StateT.run, project] at hashed
      rw [hashed]
      simp only [Functor.map_map]
    | peerPresent _ | ownerPresent _ | appendOwner _ _ _ | advanceOwner _ _ | installServer _ _ _ | installBeacon _ _ _ =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        simulateQ_spec_query, implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
        StateT.run, source, realEffects, Functor.map_map, Prod.map, id_eq, erase, rebuild, project,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project,
        RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
      rfl
  · rw [show simulateQ (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects (.inr coin)) =
        simulateQ (ctx decode crypto key) (PqxdhServerAuthCtxAmbient.coin coin) by
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, PqxdhServerAuthCtxAmbient.coin,
        simulateQ_spec_query, implementation]]
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.coin_full]
    simp only [source, StateT.run, Functor.map_map, Prod.map, id_eq, erase, rebuild, project,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
    rfl


/-- Complete adaptive native publication and installation effects preserve the same full source operational journal and actual World ledger. -/
theorem program_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) A) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects work)).run before =
      (simulateQ source work).run (erase before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ erase (query_source decode crypto key) work before

/-- Native stateful work retains all receipt and platform coordinates while normalizing only selected public-input instrumentation in the operational source journal. -/
theorem lower_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : P × State n) :
    Prod.map id (fun state => (state.1, erase state.2)) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate source work).run (before.1, erase before.2) := by
  have actual := program_source decode crypto key (work.run before.1) before.2
  have mapped := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) actual
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower, StateT.run,
    Functor.map_map, Prod.map, id_eq] using mapped

private theorem environment_query (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world query)).run before =
      (source (.inl query)).run (erase before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world,
    simulateQ_spec_query, implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
    StateT.run, source, realEffects, Functor.map_map, Prod.map, id_eq, erase, rebuild, project,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
  rfl

/-- The original environment installer and abort programs keep the full operational source journal together with their original World and cache effects. -/
theorem environment_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) A) (before : State n) :
    Prod.map id erase <$>
      (simulateQ (implementation decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work)).run before =
      (simulateQ (fun query => source (.inl query)) work).run (erase before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ erase (environment_query decode crypto key) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.lower_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.lower_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.environment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.environment_source

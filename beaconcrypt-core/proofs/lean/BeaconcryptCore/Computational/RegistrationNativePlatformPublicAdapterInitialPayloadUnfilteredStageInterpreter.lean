-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource
/-! The actual unfiltered source component shares the same concrete native World and public-input-only quotient. All unchanged source effects retain their original replies and charges; only selected nonce admission changes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View world realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource (component)
open RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame (IsSeal)
variable {n : Nat} {A : Type}

noncomputable def ctx (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl Spec (StateT (State n) ProbComp) := fun query before =>
  (fun result => (result.1,
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx query result.1 before.1, result.2))) <$>
      (component decode crypto key query).run before.2

noncomputable def implementation (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (State n) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift world query
  | .inr query => ctx decode crypto key query

/-- Every unchanged source request keeps its exact original charged World and component semantics. -/
theorem nonseal_ctx (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : Spec.Domain) (excluded : ¬ IsSeal query) :
    ctx (n := n) decode crypto key query =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.ctx decode crypto key query := by
  funext before
  simp only [ctx, RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.ctx, StateT.run,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.query_source decode crypto key query excluded]

/-- Complete adaptive source programs without selected seals retain the original concrete World ledger and every component history. -/
theorem program_nonseal (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp Spec A) (bounded : work.IsQueryBoundP IsSeal 0) :
    simulateQ (ctx (n := n) decode crypto key) work =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.ctx decode crypto key) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have excluded := bounded.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query, nonseal_ctx decode crypto key query excluded]
    apply bind_congr
    intro reply
    exact ih reply (by simpa only [ite_eq_right excluded] using bounded.2 reply)

/-- The unfiltered charged Stage source preserves complete operational history under the same public-input-only quotient. -/
theorem query_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain) (before : State n) :
    Prod.map id erase <$> (implementation decode crypto key query).run before =
    Prod.map id erase <$> (implementation decode crypto key query).run (erase before) := by
  cases query with
  | inl native => exact RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.ledger_query decode crypto key (.inl native) before
  | inr request =>
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.query_frame decode crypto key request before.2
    have mapped := congrArg (Functor.map (fun result => (result.1,
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx request result.1 before.1, result.2)))) actual
    simpa only [implementation, ctx, StateT.run, Functor.map_map, Prod.map, id_eq, erase] using mapped

/-- At the literal selected encryption boundary, the unfiltered source executes actual sealing and records the original commitment charge at every nonce. -/
theorem sealing_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : State n) :
    (simulateQ (ctx decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input)).run before =
      Prod.map some id <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.sealing crypto key input).run before := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query,
    ctx, component, StateT.run, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
    Option.isSome_some, ite_true,
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.sealing,
    bind_pure_comp, Prod.map, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.nonseal_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.nonseal_ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.program_nonseal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.program_nonseal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.query_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.query_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.sealing_source

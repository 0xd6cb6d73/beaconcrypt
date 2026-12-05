-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! The actual restricted World source and all selected-stage CTX ledger charges are lowered into the same ordinary one-key client before taking its public random quotient. Original peer/owner tables, seed resolution, receipt/P results and source effect counters remain exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler (Source Public Allowed)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure (charge chargeCtx)
variable {n : Nat} {A : Type}

noncomputable def source : QueryImpl (Source n) (StateT (State n) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .inl query => RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query
  | .inr query => fun before => do
      let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query query
      pure (answer, chargeCtx query answer before)

def chargePublic (query : RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Command)
    (answer : RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec.Range query) (before : State n) : State n :=
  match query with
  | .coin _ => charge .coin before
  | .hash _ => charge .hash before
  | .sealRecord _ _ _ => if answer.isSome then charge .hash before else before
  | .openRecord bytes => if (RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode bytes).isSome then charge .hash before else before

noncomputable def publicHandler : QueryImpl (Public n) (StateT (State n)
    (OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec))
  | .inl query => RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.publicEffects query
  | .inr query => fun before => do
      let answer ← RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec.query query
      pure (answer, chargePublic query answer before)

/-- The complete actual source handler has the public request certificate at each internally admitted stage query. -/
theorem query_safe (query : (Source n).Domain) (allowed : Allowed query) (before : State n) :
    AllQueriesSatisfy ((source query).run before)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed := by
  cases query with
  | inl query => exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.effects_safe query before
  | inr query => exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr allowed) (fun _ => by trivial)

/-- Every actual adaptive admitted stage retains that same source certificate, including World table sampling and all counter charges. -/
theorem program_safe (work : OracleComp (Source n) A) (allowed : AllQueriesSatisfy work Allowed) (before : State n) :
    AllQueriesSatisfy ((simulateQ source work).run before)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind
      (query_safe query ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1 before)
      (fun result => ih result.1 (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 result.1) result.2)

/-- The original source query and its exact source World ledger compile to the constructed public ideal stage query. -/
theorem query_compile (query : (Source n).Domain) (allowed : Allowed query) (before : State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile ((source query).run before)
      (query_safe query allowed before) =
      (simulateQ publicHandler (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.publicQuery ⟨query,allowed⟩)).run before := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.publicQuery, simulateQ_spec_query,
      publicHandler, source]
    rfl
  | inr query =>
    have admitted : RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed query := allowed
    change RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile
      (do let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query query; pure (answer, chargeCtx query answer before)) _ = _
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_bind _ _
      ((allQueriesSatisfy_query_iff query _).mpr admitted) (fun _ => by trivial),
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_query query admitted]
    rcases query with ((coin | (hash | input)) | raw) | known
    all_goals first | exact False.elim allowed | rfl

/-- Lowering the whole admitted stage through the actual World effects gives exactly its public ideal compiler, with every World and source reply poststate retained. -/
theorem program_compile (work : OracleComp (Source n) A) (allowed : AllQueriesSatisfy work Allowed) (before : State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile ((simulateQ source work).run before)
      (program_safe work allowed before) =
      (simulateQ publicHandler (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile work allowed)).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    have stageStep : RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile (liftM ((Source n).query query) >>= next) allowed = (do
        let answer ← RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.publicQuery
          ⟨query,((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile (next answer)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 answer)) := rfl
    rw [stageStep]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_bind _ _
      (query_safe query ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1 before)
      (fun result => program_safe (next result.1) (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 result.1) result.2),
      query_compile]
    exact bind_congr fun result => ih result.1 (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 result.1) result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.query_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.query_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.query_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.query_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.program_compile
